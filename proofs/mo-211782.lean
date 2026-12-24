import OMAStatements.S_mo_211782
import Mathlib

/-!
# mo-211782: every finite planar graph is a coin graph (Koebe-Andreev-Thurston)

Proof outline.
1. A straight-line drawing gives a topological plane drawing; the DartMap kit of
   `proofs/wp-harborth-s-conjecture.R1.H1.lean` (copied below with credit) turns it into a simple
   genus-0 triangulation `T` containing `G`.
2. Edges of `T` between vertices of `G` that are not edges of `G` are split (delete the edge, put a
   new vertex in the quadrilateral and join it to the four corners), so `G` becomes an induced
   subgraph; three nested stellar subdivisions give an outer face without vertices of `G`.
3. Radii: with log radii `x` (zero on the outer face), the angle sums `σ(x)` are compared with `2π`;
   a minimizer of `½|2π - σ|²` on a large ball has the admissible descent direction `-(2π - σ)`
   (the gap estimate uses the face counts `F₃(W) ≤ 2|W| - 5`, proved from the genus-0 exactness
   of the kit), and the derivative there is a negative definite quadratic form, so `σ = 2π`.
4. Layout: face frames from the face potential (exactness) after an integer flow correction,
   positions from the vertex potential of the dual map.
5. Injectivity: signed crossings with a horizontal ray show that open inner triangles are disjoint;
   sectors of inner disks lie in their triangles, which gives disjoint disks and tangency exactly
   along edges.
-/

-- The DartMap kit (sections TopoBridge, PermCycles, DartMap, GridDartMap, Triangulate, Homology and
-- the first lemmas of TriangulationStar) is copied from the accepted proof
-- proofs/wp-harborth-s-conjecture.R1.H1.lean (Credit: @carterleffen), whose TopoBridge part adapts the
-- lattice-corridor machinery of proofs/wp-barnette-s-conjecture.lean (Apache-2.0, OpenAI openai/math).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a2436a19433ca5b879beb97654d90ee16fabaa4/proofs/wp-harborth-s-conjecture.R1.H1.lean (via LTS Wiki)



namespace FaryProof

-- Local copies of the planarity notions of `statements/wp-harborth-s-conjecture.lean` (@matejpekar)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def TopoPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e)) ∧
    (∀ e, Sym2.map pos e.1 = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval, (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 →
      arc e s ≠ arc f t)

-- ============================================================================
-- Section 1: Topological Plane Embeddings to Finite Grid Minors
-- (Adapted from Apache-2.0 Barnette lattice-minor bridge, OpenAI openai/math)
-- ============================================================================

section TopoBridge
open scoped unitInterval

structure PlaneEmbedding {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  point_injective : Function.Injective point
  arc : ∀ (v w : V), G.Adj v w → Path (point v) (point w)
  arc_injective : ∀ (v w : V) (h : G.Adj v w), Function.Injective (arc v w h)
  arc_reverse : ∀ (v w : V) (h : G.Adj v w), arc w v h.symm = (arc v w h).symm
  arc_avoids_vertices : ∀ (v w : V) (h : G.Adj v w) (t : unitInterval) (z : V),
    arc v w h t = point z → (t = 0 ∧ z = v) ∨ (t = 1 ∧ z = w)
  interiors_disjoint : ∀ (v w x y : V) (h : G.Adj v w) (k : G.Adj x y)
    (t s : unitInterval), t ≠ 0 → t ≠ 1 → s ≠ 0 → s ≠ 1 →
    arc v w h t = arc x y k s → (v = x ∧ w = y) ∨ (v = y ∧ w = x)

private def planeToProd (p : Plane) : ℝ × ℝ := (p 0, p 1)

private lemma planeToProd_injective : Function.Injective planeToProd := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma planeToProd_continuous : Continuous planeToProd :=
  Continuous.prodMk ((EuclideanSpace.proj (0 : Fin 2)).continuous)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous)

private theorem planeEmbeddingOfIsPlanar {V : Type} {G : SimpleGraph V}
    (hp : TopoPlanar G) : Nonempty (PlaneEmbedding G) := by
  classical
  obtain ⟨pos, A, hi, hinj, hend, hav, hdis⟩ := hp
  let pos' : V → ℝ × ℝ := fun v => planeToProd (pos v)
  have hi' : Function.Injective pos' := planeToProd_injective.comp hi
  let e {v w : V} (h : G.Adj v w) : G.edgeSet := ⟨s(v, w), h⟩
  have rev {v w : V} (h : G.Adj v w) : e h.symm = e h := Subtype.ext (Sym2.eq_swap ..)
  have ends {v w : V} (h : G.Adj v w) :
      (pos v = A (e h) 0 ∧ pos w = A (e h) 1) ∨ (pos v = A (e h) 1 ∧ pos w = A (e h) 0) :=
    Sym2.eq_iff.mp (hend (e h))
  let f {v w : V} (h : G.Adj v w) : unitInterval → unitInterval :=
    if pos v = A (e h) 0 then id else unitInterval.symm
  let p {v w : V} (h : G.Adj v w) : Path (pos' v) (pos' w) := {
    toFun := fun t => planeToProd (A (e h) (f h t))
    continuous_toFun := planeToProd_continuous.comp
      ((A (e h)).continuous.comp (by
        dsimp [f]; split <;> first | exact continuous_id | exact unitInterval.continuous_symm))
    source' := by
      rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
      · simp [pos', f, a]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp only [pos', f, if_neg hn, unitInterval.symm_zero]
        exact congrArg planeToProd a.symm
    target' := by
      rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
      · simp [pos', f, a, b]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp [pos', f, hn, b] }
  have interior {v w : V} (h : G.Adj v w) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      ((f h t : unitInterval) : ℝ) ∈ Set.Ioo 0 1 := by
    have a : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => h0 (Subtype.ext he.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h1 (Subtype.ext he))
    dsimp [f]; split
    · exact ⟨a, b⟩
    · exact ⟨by change 0 < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < 1; linarith⟩
  refine ⟨⟨pos', hi', fun _ _ h => p h, ?_, ?_, ?_, ?_⟩⟩
  · intro v w h
    exact planeToProd_injective.comp ((hinj (e h)).comp (by
      dsimp [f]; split <;> first | exact Function.injective_id | exact unitInterval.symm_bijective.injective))
  · intro v w h
    apply Path.ext; funext t
    change planeToProd (A (e h.symm) (f h.symm t)) =
      planeToProd (A (e h) (f h (unitInterval.symm t)))
    congr 1
    dsimp only [f]; rw [rev h]
    rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
    · have hn : pos w ≠ A (e h) 0 := fun he => h.ne (hi (a.trans he.symm))
      simp [a, hn]
    · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
      simp [b, hn]
  · intro v w h t z he
    by_cases h0 : t = 0
    · subst t; exact Or.inl ⟨rfl, hi' (he.symm.trans (p h).source)⟩
    by_cases h1 : t = 1
    · subst t; exact Or.inr ⟨rfl, hi' (he.symm.trans (p h).target)⟩
    exact False.elim (hav _ _ (interior h t h0 h1) z (planeToProd_injective he))
  · intro v w x y h k t s a b c d he
    apply Sym2.eq_iff.mp
    have he' : A (e h) (f h t) = A (e k) (f k s) := planeToProd_injective he
    exact congrArg Subtype.val (show e h = e k from by
      by_contra hn
      exact hdis _ _ hn _ _ (interior h t a b) (interior k s c d) he')

namespace PlaneEmbedding
noncomputable section

variable {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)

def curve (d : G.Dart) : Path (E.point d.fst) (E.point d.snd) :=
  E.arc d.fst d.snd d.adj

@[local simp] theorem curve_zero (d : G.Dart) : E.curve d 0 = E.point d.fst :=
  (E.curve d).source

@[local simp] theorem curve_one (d : G.Dart) : E.curve d 1 = E.point d.snd :=
  (E.curve d).target

theorem curve_injective (d : G.Dart) : Function.Injective (E.curve d) :=
  E.arc_injective d.fst d.snd d.adj

theorem curve_symm (d : G.Dart) (t : unitInterval) :
    E.curve d.symm t = E.curve d (unitInterval.symm t) := by
  change E.arc d.snd d.fst d.adj.symm t = _
  rw [E.arc_reverse]
  rfl

theorem curve_eq_point_iff (d : G.Dart) (t : unitInterval) (v : V) :
    E.curve d t = E.point v ↔ (t = 0 ∧ v = d.fst) ∨ (t = 1 ∧ v = d.snd) := by
  constructor
  · exact E.arc_avoids_vertices d.fst d.snd d.adj t v
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem curve_eq_curve_interior {d e : G.Dart} {t s : unitInterval}
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : E.curve d t = E.curve e s) : d = e ∨ d = e.symm := by
  rcases E.interiors_disjoint d.fst d.snd e.fst e.snd d.adj e.adj
    t s ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))

private def third : unitInterval := ⟨1 / 3, by norm_num⟩
private def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

def trace (d : G.Dart) (a b : unitInterval) : Set (ℝ × ℝ) :=
  (E.curve d) '' Set.Icc a b

theorem trace_compact (d : G.Dart) (a b : unitInterval) : IsCompact (E.trace d a b) :=
  isCompact_Icc.image (E.curve d).continuous

theorem trace_preconnected (d : G.Dart) (a b : unitInterval) : IsPreconnected (E.trace d a b) :=
  isPreconnected_Icc.image _ (E.curve d).continuous.continuousOn

def branch (v : V) : Set (ℝ × ℝ) :=
  {E.point v} ∪ ⋃ d : {d : G.Dart // d.fst = v}, E.trace d.val 0 third

def core (d : G.Dart) : Set (ℝ × ℝ) := E.trace d third twoThirds

theorem branch_point (v : V) : E.point v ∈ E.branch v := Or.inl rfl

theorem branch_compact [Finite V] (v : V) : IsCompact (E.branch v) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  exact isCompact_singleton.union (isCompact_iUnion fun d => E.trace_compact d.val 0 third)

theorem core_compact (d : G.Dart) : IsCompact (E.core d) := E.trace_compact _ _ _

theorem core_preconnected (d : G.Dart) : IsPreconnected (E.core d) := E.trace_preconnected _ _ _

private theorem initial_meeting {d e : G.Dart} {t s : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 3) (hs : (s : ℝ) ≤ 1 / 3)
    (h : E.curve d t = E.curve e s) : d.fst = e.fst := by
  have ht₁ : t ≠ 1 := by intro heq; subst t; norm_num at ht
  have hs₁ : s ≠ 1 := by intro heq; subst s; norm_num at hs
  by_cases ht₀ : t = 0
  · subst t; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact h.2
    · exact (hs₁ h.1).elim
  by_cases hs₀ : s = 0
  · subst s; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff d t e.fst).mp h with h | h
    · exact h.2.symm
    · exact (ht₁ h.1).elim
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with heq | heq
  · exact congrArg (fun d : G.Dart => d.fst) heq
  · subst d; rw [E.curve_symm] at h
    have hp := congrArg Subtype.val (E.curve_injective e h)
    simp only [unitInterval.coe_symm_eq] at hp
    linarith

theorem branch_disjoint {v w : V} (hvw : v ≠ w) : Disjoint (E.branch v) (E.branch w) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hvw (E.point_injective (hp.symm.trans hq))
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hq
    have ha : E.curve d t = E.point v := heq.trans hp
    rcases (E.curve_eq_point_iff d t v).mp ha with ha | ha
    · exact hvw (ha.2.trans hd)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this; norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    have ha : E.curve d t = E.point w := heq.trans hq
    rcases (E.curve_eq_point_iff d t w).mp ha with ha | ha
    · exact hvw (hd.symm.trans ha.2.symm)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this; norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    obtain ⟨⟨e, he⟩, s, hs, heq'⟩ := Set.mem_iUnion.mp hq
    exact hvw (hd.symm.trans ((E.initial_meeting ht.2 hs.2 (heq.trans heq'.symm)).trans he))

private theorem middle_nonendpoint {t : unitInterval} (ht : t ∈ Set.Icc third twoThirds) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro h; have hh : (1 : ℝ) / 3 ≤ t := ht.1; rw [h] at hh; norm_num at hh
  · intro h; have hh : (t : ℝ) ≤ 2 / 3 := ht.2; rw [h] at hh; norm_num at hh

theorem core_avoids_vertices (d : G.Dart) (v : V) : E.point v ∉ E.core d := by
  rintro ⟨t, ht, heq⟩
  have hn := middle_nonendpoint ht
  rcases (E.curve_eq_point_iff d t v).mp heq with h | h
  · exact hn.1 h.1
  · exact hn.2 h.1

theorem core_disjoint {d e : G.Dart} (hde : d.edge ≠ e.edge) :
    Disjoint (E.core d) (E.core e) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, heq⟩ ⟨s, hs, heq'⟩
  obtain ⟨ht₀, ht₁⟩ := middle_nonendpoint ht
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ (heq.trans heq'.symm) with h | h
  · exact hde (congrArg SimpleGraph.Dart.edge h)
  · exact hde ((congrArg SimpleGraph.Dart.edge h).trans e.edge_symm)

theorem branch_core_disjoint {v : V} {e : G.Dart}
    (hv₁ : v ≠ e.fst) (hv₂ : v ≠ e.snd) : Disjoint (E.branch v) (E.core e) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp
  · exact E.core_avoids_vertices e v (hp ▸ hq)
  obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨s, hs, heq'⟩ := hq
  have h : E.curve d t = E.curve e s := heq.trans heq'.symm
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  have ht₁ : t ≠ 1 := by
    intro heq; have hh : (t : ℝ) ≤ 1 / 3 := ht.2; rw [heq] at hh; norm_num at hh
  by_cases ht₀ : t = 0
  · subst t; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact hs₀ h.1
    · exact hs₁ h.1
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact hv₁ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))
  · exact hv₂ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))

theorem branch_preconnected (v : V) : IsPreconnected (E.branch v) := by
  apply isPreconnected_of_forall (E.point v)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨{E.point v}, Set.subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    refine ⟨E.trace d.val 0 third, fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨d, hx⟩),
      ?_, hd, E.trace_preconnected _ _ _⟩
    refine ⟨0, ⟨le_rfl, by change (0 : ℝ) ≤ 1 / 3; norm_num⟩, ?_⟩
    simpa only [E.curve_zero] using congrArg E.point d.property

theorem branch_connected (v : V) : IsConnected (E.branch v) :=
  ⟨⟨_, E.branch_point v⟩, E.branch_preconnected v⟩

private theorem third_le_twoThirds : third ≤ twoThirds := by
  change (1 : ℝ) / 3 ≤ 2 / 3; norm_num

private theorem symm_third : unitInterval.symm third = twoThirds := by
  apply Subtype.ext; change 1 - (1 : ℝ) / 3 = 2 / 3; norm_num

theorem core_connected (d : G.Dart) : IsConnected (E.core d) :=
  ⟨⟨E.curve d third, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩, E.core_preconnected d⟩

theorem branch_core_meets (d : G.Dart) :
    (E.branch d.fst ∩ E.core d).Nonempty ∧ (E.branch d.snd ∩ E.core d).Nonempty := by
  constructor
  · refine ⟨E.curve d third, ?_, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d, rfl⟩, third, ⟨by change (0 : ℝ) ≤ 1 / 3; norm_num, le_rfl⟩, rfl⟩)
  · refine ⟨E.curve d twoThirds, ?_, twoThirds, ⟨third_le_twoThirds, le_rfl⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d.symm, rfl⟩, third,
      ⟨by change (0 : ℝ) ≤ 1 / 3; norm_num, le_rfl⟩, by rw [E.curve_symm, symm_third]⟩)

theorem finite_positive_radius {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (r a), lt_min hδ (hr a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨δ, hδ, h⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun i => h i (Finset.mem_univ i)⟩

theorem uniform_thickening {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hK : ∀ i, IsCompact (K i)) (R : ι → ι → Prop)
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, R i j →
      Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) := by
  classical
  let J := {p : ι × ι // R p.1 p.2}
  have hex (p : J) : ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (K p.val.1)) (Metric.thickening δ (K p.val.2)) :=
    (hR _ _ p.property).exists_thickenings (hK _) (hK _).isClosed
  choose r hr hd using hex
  obtain ⟨δ, hδ, hle⟩ := finite_positive_radius r hr
  refine ⟨δ, hδ, ?_⟩
  intro i j hij
  let p : J := ⟨(i, j), hij⟩
  exact (hd p).mono (Metric.thickening_mono (hle p) _) (Metric.thickening_mono (hle p) _)

end
end PlaneEmbedding

namespace SquareGrid
noncomputable section

def graph : SimpleGraph (ℤ × ℤ) where
  Adj a b := ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
    ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)
  symm := ⟨by
    intro a b h
    rcases h with ⟨h, he⟩ | ⟨h, he⟩
    · exact Or.inl ⟨h.symm, he.symm⟩
    · exact Or.inr ⟨h.symm, he.symm⟩⟩
  loopless := ⟨by intro a h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

def cell (δ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (δ * z.1) (δ * ((z.1 : ℝ) + 1)) ×ˢ Set.Icc (δ * z.2) (δ * ((z.2 : ℝ) + 1))

def cells (δ : ℝ) (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | (cell δ z ∩ K).Nonempty}

theorem cell_closed (δ : ℝ) (z : ℤ × ℤ) : IsClosed (cell δ z) :=
  isClosed_Icc.prod isClosed_Icc

theorem cell_cover {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ∃ z, p ∈ cell δ z := by
  refine ⟨(⌊p.1 / δ⌋, ⌊p.2 / δ⌋), ?_⟩
  constructor <;> constructor
  · exact by simpa only [mul_comm] using (le_div_iff₀ hδ).mp (Int.floor_le (p.1 / δ))
  · exact le_of_lt (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.1 / δ)))
  · exact by simpa only [mul_comm] using (le_div_iff₀ hδ).mp (Int.floor_le (p.2 / δ))
  · exact le_of_lt (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.2 / δ)))

theorem subset_union_cells {δ : ℝ} (hδ : 0 < δ) (K : Set (ℝ × ℝ)) :
    K ⊆ ⋃ z : cells δ K, cell δ z.val := by
  intro p hp
  obtain ⟨z, hz⟩ := cell_cover hδ p
  exact Set.mem_iUnion.mpr ⟨⟨z, p, hz, hp⟩, hz⟩

private theorem int_bound_of_cell {δ R : ℝ} (hδ : 0 < δ) {a : ℤ} {x : ℝ}
    (hx : -R ≤ x ∧ x ≤ R) (ha : δ * a ≤ x ∧ x ≤ δ * ((a : ℝ) + 1)) :
    -(R / δ + 1) ≤ (a : ℝ) ∧ (a : ℝ) ≤ R / δ + 1 := by
  have hu : (a : ℝ) ≤ R / δ := (le_div_iff₀ hδ).mpr (by nlinarith [ha.1, hx.2])
  have hl : -R / δ ≤ (a : ℝ) + 1 := (div_le_iff₀ hδ).mpr (by nlinarith [ha.2, hx.1])
  rw [neg_div] at hl
  constructor <;> linarith

theorem cells_finite {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : (cells δ K).Finite := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_int_ge (R / δ + 1)
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  rintro z ⟨p, hp, hpK⟩
  have hp₁ : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp ((norm_fst_le p).trans (hR p hpK))
  have hp₂ : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp ((norm_snd_le p).trans (hR p hpK))
  obtain ⟨hz₁, hz₁'⟩ := int_bound_of_cell hδ hp₁ hp.1
  obtain ⟨hz₂, hz₂'⟩ := int_bound_of_cell hδ hp₂ hp.2
  have hb₁ : (-(N : ℝ)) ≤ z.1 ∧ (z.1 : ℝ) ≤ N := by constructor <;> linarith
  have hb₂ : (-(N : ℝ)) ≤ z.2 ∧ (z.2 : ℝ) ≤ N := by constructor <;> linarith
  exact ⟨⟨by exact_mod_cast hb₁.1, by exact_mod_cast hb₁.2⟩,
    ⟨by exact_mod_cast hb₂.1, by exact_mod_cast hb₂.2⟩⟩

theorem dist_le_of_mem_cell {δ : ℝ} {z : ℤ × ℤ} {p q : ℝ × ℝ}
    (hp : p ∈ cell δ z) (hq : q ∈ cell δ z) : dist p q ≤ δ := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem cell_subset_thickening {δ ε : ℝ} (hδε : δ < ε) {K : Set (ℝ × ℝ)}
    {z : ℤ × ℤ} (hz : z ∈ cells δ K) : cell δ z ⊆ Metric.thickening ε K := by
  obtain ⟨q, hq, hqK⟩ := hz
  intro p hp
  exact Metric.mem_thickening_iff.mpr ⟨q, hqK, (dist_le_of_mem_cell hp hq).trans_lt hδε⟩

theorem cells_disjoint {δ ε : ℝ} (hδε : δ < ε) {K L : Set (ℝ × ℝ)}
    (hKL : Disjoint (Metric.thickening ε K) (Metric.thickening ε L)) :
    Disjoint (cells δ K) (cells δ L) := by
  rw [Set.disjoint_left] at hKL ⊢
  intro z hz hz'
  have ⟨p, hp, _⟩ := hz
  exact hKL (cell_subset_thickening hδε hz hp) (cell_subset_thickening hδε hz' hp)

theorem finite_closed_cover_preconnected {ι α : Type*} [Finite ι] [TopologicalSpace α]
    (H : SimpleGraph ι) (K : Set α) (C : ι → Set α)
    (hK : IsPreconnected K) (hC : ∀ i, IsClosed (C i))
    (hcover : K ⊆ ⋃ i, C i) (hne : ∀ i, (K ∩ C i).Nonempty)
    (hjoin : ∀ p ∈ K, ∀ i j, p ∈ C i → p ∈ C j → H.Reachable i j) :
    H.Preconnected := by
  classical
  intro a b
  by_contra hab
  let U : Set α := ⋃ i : {i // H.Reachable a i}, C i.val
  let W : Set α := ⋃ i : {i // ¬H.Reachable a i}, C i.val
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hUW : K ⊆ U ∪ W := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases hai : H.Reachable a i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
  have haU : (K ∩ U).Nonempty := by
    obtain ⟨p, hpK, hpa⟩ := hne a
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨a, .rfl⟩, hpa⟩⟩
  have hbW : (K ∩ W).Nonempty := by
    obtain ⟨p, hpK, hpb⟩ := hne b
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨b, hab⟩, hpb⟩⟩
  obtain ⟨p, hpK, hpU, hpW⟩ := isPreconnected_closed_iff.mp hK U W hU hW hUW haU hbW
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpW
  exact j.property (i.property.trans (hjoin p hpK i.val j.val hi hj))

private theorem coordinates_close {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} {p : ℝ}
    (ha : δ * a ≤ p ∧ p ≤ δ * ((a : ℝ) + 1))
    (hb : δ * b ≤ p ∧ p ≤ δ * ((b : ℝ) + 1)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hab : (a : ℝ) ≤ (b : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (ha.1.trans hb.2)
  have hba : (b : ℝ) ≤ (a : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (hb.1.trans ha.2)
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hba⟩

theorem reachable_of_common_point {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ K) (a b : cells δ K)
    (ha : p ∈ cell δ a.val) (hb : p ∈ cell δ b.val) :
    (graph.induce (cells δ K)).Reachable a b := by
  obtain ⟨hx, hx'⟩ := coordinates_close hδ ha.1 hb.1
  obtain ⟨hy, hy'⟩ := coordinates_close hδ ha.2 hb.2
  let c : cells δ K := ⟨(b.val.1, a.val.2), p, ⟨hb.1, ha.2⟩, hp⟩
  have hac : (graph.induce (cells δ K)).Reachable a c := by
    by_cases h : a.val.1 = b.val.1
    · have heq : a = c := Subtype.ext (Prod.ext h rfl); rw [← heq]
    · apply SimpleGraph.Adj.reachable; change graph.Adj a.val c.val
      exact Or.inl ⟨by dsimp [c]; omega, rfl⟩
  have hcb : (graph.induce (cells δ K)).Reachable c b := by
    by_cases h : a.val.2 = b.val.2
    · have heq : c = b := Subtype.ext (Prod.ext rfl h); rw [heq]
    · apply SimpleGraph.Adj.reachable; change graph.Adj c.val b.val
      exact Or.inr ⟨by dsimp [c]; omega, rfl⟩
  exact hac.trans hcb

theorem cells_connected {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : IsConnected K) :
    (graph.induce (cells δ K)).Connected := by
  classical
  let _ : Fintype (cells δ K) := (cells_finite hδ hK).fintype
  have hone : Nonempty (cells δ K) := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨z, hz⟩ := cell_cover hδ p
    exact ⟨⟨z, p, hz, hp⟩⟩
  refine ⟨finite_closed_cover_preconnected _ K (fun z : cells δ K => cell δ z.val)
    hc.isPreconnected (fun _ => cell_closed _ _) (subset_union_cells hδ K) ?_ ?_⟩
  · intro z; obtain ⟨p, hp, hpK⟩ := z.property; exact ⟨p, hpK, hp⟩
  · intro p hp a b ha hb; exact reachable_of_common_point hδ hp a b ha hb

end
end SquareGrid

structure CorridorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  corridor : G.Dart → Set W
  branch_finite : ∀ v, (branch v).Finite
  corridor_finite : ∀ d, (corridor d).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  corridor_connected : ∀ d, (H.induce (corridor d)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  corridors_disjoint : ∀ d e, d.edge ≠ e.edge → Disjoint (corridor d) (corridor e)
  nonincident_disjoint : ∀ v d, v ≠ d.fst → v ≠ d.snd → Disjoint (branch v) (corridor d)
  incident_meets : ∀ d, (branch d.fst ∩ corridor d).Nonempty ∧ (branch d.snd ∩ corridor d).Nonempty

namespace PlaneEmbedding
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (E : PlaneEmbedding G)

private def allSets : V ⊕ G.Dart → Set (ℝ × ℝ)
  | .inl v => E.branch v
  | .inr d => E.core d

private def apart : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | .inl v, .inl w => v ≠ w
  | .inl v, .inr d => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inl v => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inr e => d.edge ≠ e.edge

private theorem allSets_compact (i : V ⊕ G.Dart) : IsCompact (E.allSets i) := by
  cases i with
  | inl v => exact E.branch_compact v
  | inr d => exact E.core_compact d

omit [Fintype V] in
private theorem allSets_disjoint (i j : V ⊕ G.Dart) (h : apart i j) :
    Disjoint (E.allSets i) (E.allSets j) := by
  cases i with
  | inl v =>
    cases j with
    | inl w => exact E.branch_disjoint h
    | inr d => exact E.branch_core_disjoint h.1 h.2
  | inr d =>
    cases j with
    | inl v => exact (E.branch_core_disjoint h.1 h.2).symm
    | inr e => exact E.core_disjoint h

include E in
theorem exists_lattice_corridor_model : Nonempty (CorridorModel G SquareGrid.graph) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  obtain ⟨ε, hε, hsep⟩ := uniform_thickening E.allSets E.allSets_compact apart E.allSets_disjoint
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hdis (i j : V ⊕ G.Dart) (h : apart i j) :
      Disjoint (SquareGrid.cells δ (E.allSets i)) (SquareGrid.cells δ (E.allSets j)) :=
    SquareGrid.cells_disjoint hδε (hsep i j h)
  refine ⟨{
    branch := fun v => SquareGrid.cells δ (E.branch v)
    corridor := fun d => SquareGrid.cells δ (E.core d)
    branch_finite := fun v => SquareGrid.cells_finite hδ (E.branch_compact v)
    corridor_finite := fun d => SquareGrid.cells_finite hδ (E.core_compact d)
    branch_connected := fun v => SquareGrid.cells_connected hδ (E.branch_compact v) (E.branch_connected v)
    corridor_connected := fun d => SquareGrid.cells_connected hδ (E.core_compact d) (E.core_connected d)
    branches_disjoint := fun v w h => hdis (.inl v) (.inl w) h
    corridors_disjoint := fun d e h => hdis (.inr d) (.inr e) h
    nonincident_disjoint := fun v d h₁ h₂ => hdis (.inl v) (.inr d) ⟨h₁, h₂⟩
    incident_meets := ?_
  }⟩
  intro d
  have meets {K L : Set (ℝ × ℝ)} (h : (K ∩ L).Nonempty) :
      (SquareGrid.cells δ K ∩ SquareGrid.cells δ L).Nonempty := by
    obtain ⟨p, hpK, hpL⟩ := h
    obtain ⟨z, hz⟩ := SquareGrid.cell_cover hδ p
    exact ⟨z, ⟨p, hz, hpK⟩, ⟨p, hz, hpL⟩⟩
  exact ⟨meets (E.branch_core_meets d).1, meets (E.branch_core_meets d).2⟩

end
end PlaneEmbedding

structure MinorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  branch_finite : ∀ v, (branch v).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  adjacency : ∀ v w, G.Adj v w → ∃ a ∈ branch v, ∃ b ∈ branch w, H.Adj a b

namespace WalkSelection
noncomputable section

variable {W : Type*} {H : SimpleGraph W}

theorem shortest_join {A B : Set W}
    (hex : ∃ a ∈ A, ∃ b ∈ B, H.Reachable a b) :
    ∃ (a : W) (_ : a ∈ A) (b : W) (_ : b ∈ B) (p : H.Walk a b),
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ A → x = a) ∧ (∀ x ∈ p.support, x ∈ B → x = b) := by
  classical
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ∃ p : H.Walk a b, p.length = n
  have hp : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := hex; exact ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hlen⟩ := Nat.find_spec hp
  have minimal {x y : W} (hx : x ∈ A) (hy : y ∈ B) (q : H.Walk x y) : p.length ≤ q.length := by
    rw [hlen]; exact Nat.find_min' hp ⟨x, hx, y, hy, q, rfl⟩
  have hpath : p.IsPath := by
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact p.isPath_of_length_eq_dist (le_antisymm (hq ▸ minimal ha hb q) (SimpleGraph.dist_le p))
  refine ⟨a, ha, b, hb, p, hpath, ?_, ?_⟩
  · intro x hx hxA; by_contra hxa
    exact (not_lt_of_ge (minimal hxA hb (p.dropUntil x hx))) (p.length_dropUntil_lt_length hx hxa)
  · intro x hx hxB; by_contra hxb
    exact (not_lt_of_ge (minimal ha hxB (p.takeUntil x hx))) (p.length_takeUntil_lt_length hx hxb)

structure CleanConnection (A B C : Set W) where
  start : W
  finish : W
  start_mem : start ∈ A
  finish_mem : finish ∈ B
  walk : H.Walk start finish
  isPath : walk.IsPath
  support_subset : ∀ x ∈ walk.support, x ∈ C
  clean_start : ∀ x ∈ walk.support, x ∈ A → x = start
  clean_finish : ∀ x ∈ walk.support, x ∈ B → x = finish

theorem exists_clean_connection {A B C : Set W}
    (hC : (H.induce C).Connected) (hA : (A ∩ C).Nonempty) (hB : (B ∩ C).Nonempty) :
    Nonempty (CleanConnection (H := H) A B C) := by
  classical
  obtain ⟨a, ha, haC⟩ := hA
  obtain ⟨b, hb, hbC⟩ := hB
  obtain ⟨u, hu, v, hv, p, hpath, hcleanA, hcleanB⟩ :=
    shortest_join (H := H.induce C) (A := {x | x.val ∈ A}) (B := {x | x.val ∈ B})
      ⟨⟨a, haC⟩, ha, ⟨b, hbC⟩, hb, hC _ _⟩
  let f : H.induce C →g H := ⟨Subtype.val, fun h => h⟩
  let q : H.Walk u.val v.val := p.map f
  have hs : q.support = p.support.map Subtype.val := p.support_map _
  refine ⟨{
    start := u.val
    finish := v.val
    start_mem := hu
    finish_mem := hv
    walk := q
    isPath := hpath.map Subtype.val_injective
    support_subset := ?_
    clean_start := ?_
    clean_finish := ?_
  }⟩
  · intro x hx; rw [hs] at hx; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; exact z.property
  · intro x hx hxA; rw [hs] at hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanA z hz hxA)
  · intro x hx hxB; rw [hs] at hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanB z hz hxB)

namespace CleanConnection
variable {A B C : Set W} (p : CleanConnection (H := H) A B C)

def leftSet : Set W := {x | x ∈ p.walk.dropLast.support}

theorem leftSet_finite : p.leftSet.Finite := p.walk.dropLast.support.finite_toSet

theorem leftSet_connected : (H.induce p.leftSet).Connected :=
  p.walk.dropLast.connected_induce_support

theorem start_mem_leftSet : p.start ∈ p.leftSet := p.walk.dropLast.start_mem_support

theorem leftSet_subset : p.leftSet ⊆ C := fun x hx =>
  p.support_subset x ((p.walk.isSubwalk_take _).support_subset hx)

theorem leftSet_disjoint_finish (hAB : Disjoint A B) : Disjoint p.leftSet B := by
  have hne : p.start ≠ p.finish := fun heq =>
    Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  have hn : ¬p.walk.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hd := p.isPath.support_nodup
  rw [← p.walk.support_dropLast_concat hn] at hd
  have hfinish : p.finish ∉ p.leftSet := fun h => hd.disjoint h (by simp)
  rw [Set.disjoint_left]
  intro x hx hxB
  have hs : x ∈ p.walk.support := (p.walk.isSubwalk_take _).support_subset hx
  exact hfinish (p.clean_finish x hs hxB ▸ hx)

theorem leftSet_adj_finish (hAB : Disjoint A B) : ∃ a ∈ p.leftSet, H.Adj a p.finish := by
  have hne : p.start ≠ p.finish := fun heq =>
    Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  exact ⟨p.walk.penultimate, p.walk.dropLast.end_mem_support,
    p.walk.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hne)⟩

end CleanConnection
end
end WalkSelection

namespace CorridorModel
noncomputable section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem exists_edgeDart (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

def edgeDart (e : G.edgeSet) : G.Dart := Classical.choose (exists_edgeDart e)

@[local simp] theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.val :=
  Classical.choose_spec (exists_edgeDart e)

variable (M : CorridorModel G H)

def connection (e : G.edgeSet) : WalkSelection.CleanConnection (H := H)
    (M.branch (edgeDart e).fst) (M.branch (edgeDart e).snd) (M.corridor (edgeDart e)) :=
  Classical.choice (WalkSelection.exists_clean_connection
    (M.corridor_connected _) (M.incident_meets _).1 (M.incident_meets _).2)

def extension (e : G.edgeSet) : Set W := (M.connection e).leftSet

theorem extension_finite (e : G.edgeSet) : (M.extension e).Finite :=
  (M.connection e).leftSet_finite

theorem extension_connected (e : G.edgeSet) : (H.induce (M.extension e)).Connected :=
  (M.connection e).leftSet_connected

theorem extension_subset (e : G.edgeSet) : M.extension e ⊆ M.corridor (edgeDart e) :=
  (M.connection e).leftSet_subset

theorem extension_disjoint_branch (e : G.edgeSet) (v : V) (hv : v ≠ (edgeDart e).fst) :
    Disjoint (M.extension e) (M.branch v) := by
  by_cases hs : v = (edgeDart e).snd
  · subst v
    exact (M.connection e).leftSet_disjoint_finish (M.branches_disjoint _ _ (edgeDart e).fst_ne_snd)
  · exact ((M.nonincident_disjoint _ _ hv hs).mono_right (M.extension_subset e)).symm

theorem extensions_disjoint (e f : G.edgeSet) (hef : e ≠ f) :
    Disjoint (M.extension e) (M.extension f) := by
  have hne : (edgeDart e).edge ≠ (edgeDart f).edge := by
    simpa only [edgeDart_edge] using (fun h => hef (Subtype.ext h) : e.val ≠ f.val)
  exact (M.corridors_disjoint _ _ hne).mono (M.extension_subset e) (M.extension_subset f)

def grownBranch (v : V) : Set W := M.branch v ∪
  ⋃ e : {e : G.edgeSet // (edgeDart e).fst = v}, M.extension e.val

theorem branch_subset_grown (v : V) : M.branch v ⊆ M.grownBranch v := Set.subset_union_left

theorem extension_subset_grown (e : G.edgeSet) :
    M.extension e ⊆ M.grownBranch (edgeDart e).fst :=
  fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)

theorem grownBranch_connected (v : V) : (H.induce (M.grownBranch v)).Connected := by
  obtain ⟨⟨a, ha⟩⟩ := (M.branch_connected v).nonempty
  apply H.induce_connected_of_patches a (M.branch_subset_grown v ha)
  intro x hx
  rcases hx with hx | hx
  · exact ⟨M.branch v, M.branch_subset_grown v, ha, hx, M.branch_connected v _ _⟩
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    have hext : M.extension e ⊆ M.grownBranch v := by
      simpa only [he] using M.extension_subset_grown e
    have hi : (M.branch v ∩ M.extension e).Nonempty := by
      refine ⟨(M.connection e).start, ?_, (M.connection e).start_mem_leftSet⟩
      simpa only [he] using (M.connection e).start_mem
    exact ⟨M.branch v ∪ M.extension e,
      Set.union_subset (M.branch_subset_grown v) hext, Or.inl ha, Or.inr hx,
      SimpleGraph.induce_union_connected (M.branch_connected v).preconnected
        (M.extension_connected e).preconnected hi _ _⟩

theorem grownBranches_disjoint (v w : V) (hvw : v ≠ w) :
    Disjoint (M.grownBranch v) (M.grownBranch w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (M.branches_disjoint v w hvw) hx hy
  · obtain ⟨⟨e, he⟩, hy⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e v (he ▸ hvw)) hy hx
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e w (he ▸ hvw.symm)) hx hy
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨f, hf⟩, hy⟩ := Set.mem_iUnion.mp hy
    have hef : e ≠ f := fun h => by subst f; exact hvw (he.symm.trans hf)
    exact Set.disjoint_left.mp (M.extensions_disjoint e f hef) hx hy

theorem grownBranch_adjacency (v w : V) (hvw : G.Adj v w) :
    ∃ a ∈ M.grownBranch v, ∃ b ∈ M.grownBranch w, H.Adj a b := by
  let e : G.edgeSet := ⟨s(v, w), hvw⟩
  have hAB := M.branches_disjoint _ _ (edgeDart e).fst_ne_snd
  obtain ⟨a, ha, hadj⟩ := (M.connection e).leftSet_adj_finish hAB
  have ha' : a ∈ M.grownBranch (edgeDart e).fst := M.extension_subset_grown e ha
  have hb' : (M.connection e).finish ∈ M.grownBranch (edgeDart e).snd :=
    M.branch_subset_grown _ (M.connection e).finish_mem
  have hd : (edgeDart e).edge = s(v, w) := edgeDart_edge e
  rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp hd with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact ⟨a, h₁ ▸ ha', (M.connection e).finish, h₂ ▸ hb', hadj⟩
  · exact ⟨(M.connection e).finish, h₁ ▸ hb', a, h₂ ▸ ha', hadj.symm⟩

theorem grownBranch_finite [Fintype V] (v : V) : (M.grownBranch v).Finite := by
  classical
  exact (M.branch_finite v).union (Set.finite_iUnion (fun e => M.extension_finite e.val))

def toMinorModel [Fintype V] : MinorModel G H where
  branch := M.grownBranch
  branch_finite := M.grownBranch_finite
  branch_connected := M.grownBranch_connected
  branches_disjoint := M.grownBranches_disjoint
  adjacency := M.grownBranch_adjacency

end
end CorridorModel

def GridGraph (n m : ℕ) : SimpleGraph (Fin (n + 1) × Fin (m + 1)) where
  Adj p q :=
    ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
    ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1)
  symm := ⟨by
    intro p q h
    rcases h with ⟨h, h2⟩ | ⟨h, h1⟩
    · exact Or.inl ⟨h.symm, h2.symm⟩
    · exact Or.inr ⟨h.symm, h1.symm⟩⟩
  loopless := ⟨by intro p h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

lemma gridGraph_connected (n m : ℕ) : (GridGraph n m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0, 0), ?_⟩
  rintro ⟨i, j⟩
  have hv : (GridGraph n m).Reachable (0, 0) (0, j) := by
    induction j using Fin.induction with
    | zero => exact .rfl
    | succ j ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (Or.inr ⟨Or.inl rfl, rfl⟩))
  have hh : (GridGraph n m).Reachable (0, j) (i, j) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨Or.inl rfl, rfl⟩))
  exact hv.trans hh

namespace MinorModel
noncomputable section
open scoped Classical

def pullHost {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {J : SimpleGraph U} [Fintype U] (M : MinorModel G H) (f : J ↪g H)
    (hf : ∀ v, M.branch v ⊆ Set.range f) : MinorModel G J where
  branch v := f ⁻¹' M.branch v
  branch_finite _ := Set.toFinite _
  branch_connected v := by
    let g : {x // f x ∈ M.branch v} → M.branch v := fun x => ⟨f x.val, x.property⟩
    have hg : Function.Bijective g := by
      refine ⟨fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)), ?_⟩
      intro y
      obtain ⟨x, hx⟩ := hf v y.property
      exact ⟨⟨x, hx ▸ y.property⟩, Subtype.ext hx⟩
    let e : J.induce (f ⁻¹' M.branch v) ≃g H.induce (M.branch v) :=
      { toEquiv := Equiv.ofBijective g hg
        map_rel_iff' := by intro x y; exact f.map_rel_iff }
    exact e.connected_iff.mpr (M.branch_connected v)
  branches_disjoint v w hvw := (M.branches_disjoint v w hvw).preimage f
  adjacency v w h := by
    obtain ⟨a, ha, b, hb, hab⟩ := M.adjacency v w h
    obtain ⟨a', rfl⟩ := hf v ha
    obtain ⟨b', rfl⟩ := hf w hb
    exact ⟨a', ha, b', hb, f.map_rel_iff.mp hab⟩

end
end MinorModel

private def latticePoint (r : ℕ) (p : Fin (2 * r + 2) × Fin (2 * r + 2)) : ℤ × ℤ :=
  ((p.1.val : ℤ) - r, (p.2.val : ℤ) - r)

private lemma latticePoint_injective (r : ℕ) : Function.Injective (latticePoint r) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [latticePoint] at h₁ h₂
  apply Prod.ext <;> apply Fin.ext <;> omega

private def latticeEmbedding (r : ℕ) :
    GridGraph (2 * r + 1) (2 * r + 1) ↪g SquareGrid.graph where
  toFun := latticePoint r
  inj' := latticePoint_injective r
  map_rel_iff' := by
    intro p q
    change SquareGrid.graph.Adj (latticePoint r p) (latticePoint r q) ↔
      (GridGraph (2 * r + 1) (2 * r + 1)).Adj p q
    simp only [SquareGrid.graph, GridGraph, latticePoint, Fin.ext_iff]
    omega

private lemma bounded_mem_range (r : ℕ) (z : ℤ × ℤ)
    (h₁ : z.1.natAbs ≤ r) (h₂ : z.2.natAbs ≤ r) :
    z ∈ Set.range (latticeEmbedding r) := by
  have ha : z.1 ≤ (z.1.natAbs : ℤ) := Int.le_natAbs
  have hb : -z.1 ≤ (z.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.1))
  have hc : z.2 ≤ (z.2.natAbs : ℤ) := Int.le_natAbs
  have hd : -z.2 ≤ (z.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.2))
  refine ⟨(⟨(z.1 + r).toNat, by omega⟩, ⟨(z.2 + r).toNat, by omega⟩), ?_⟩
  apply Prod.ext <;> dsimp [latticeEmbedding, latticePoint] <;> omega

private lemma finite_subset_box (s : Set (ℤ × ℤ)) (hs : s.Finite) :
    ∃ r : ℕ, s ⊆ Set.range (latticeEmbedding r) := by
  let r := ∑ z ∈ hs.toFinset, (z.1.natAbs + z.2.natAbs)
  refine ⟨r, ?_⟩
  intro z hz
  have hle : z.1.natAbs + z.2.natAbs ≤ r :=
    Finset.single_le_sum (f := fun z : ℤ × ℤ => z.1.natAbs + z.2.natAbs)
      (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr hz)
  exact bounded_mem_range r z (by omega) (by omega)

theorem exists_grid_minor {V : Type} [Fintype V] {G : SimpleGraph V}
    (hp : TopoPlanar G) :
    ∃ r : ℕ, Nonempty (MinorModel G (GridGraph (2 * r + 1) (2 * r + 1))) := by
  obtain ⟨E⟩ := planeEmbeddingOfIsPlanar hp
  obtain ⟨CM⟩ := E.exists_lattice_corridor_model
  let M := CM.toMinorModel
  let s := ⋃ v, M.branch v
  have hs : s.Finite := Set.finite_iUnion M.branch_finite
  obtain ⟨r, hr⟩ := finite_subset_box s hs
  exact ⟨r, ⟨M.pullHost (latticeEmbedding r) (fun v _ hz => hr (Set.mem_iUnion.mpr ⟨v, hz⟩))⟩⟩

namespace BranchPartition
noncomputable section
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] (H : SimpleGraph W)

omit [Fintype V] [Fintype W] [Nonempty V] in
lemma walk_crosses_boundary {S : Set W} {v w : W} (p : H.Walk v w)
    (hv : v ∈ S) (hw : w ∉ S) : ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  induction p with
  | nil => exact (hw hv).elim
  | @cons u z _ h _ ih =>
    by_cases hz : z ∈ S
    · exact ih hz hw
    · exact ⟨u, hv, z, hz, h⟩

theorem extend (hH : H.Connected) (B₀ : V → Set W)
    (hB₀ : ∀ v, (H.induce (B₀ v)).Connected)
    (hd₀ : ∀ v w, v ≠ w → Disjoint (B₀ v) (B₀ w)) :
    ∃ B : V → Set W,
      (∀ v, B₀ v ⊆ B v) ∧
      (∀ v, (H.induce (B v)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ w, ∃ v, w ∈ B v) := by
  let S : Set (V → Set W) := {B | (∀ v, B₀ v ⊆ B v) ∧
    (∀ v, (H.induce (B v)).Connected) ∧
    (∀ v w, v ≠ w → Disjoint (B v) (B w))}
  let size (B : V → Set W) := (⋃ v, B v).ncard
  have hS : S.Nonempty := ⟨B₀, fun _ => Set.Subset.rfl, hB₀, hd₀⟩
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image size (Set.toFinite _) hS
  refine ⟨B, hB.1, hB.2.1, hB.2.2, ?_⟩
  intro w
  by_contra hw
  have hwU : w ∉ ⋃ v, B v := by simpa only [Set.mem_iUnion] using hw
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a₀⟩ := (hB.2.1 v₀).nonempty
  obtain ⟨p⟩ := hH a₀.val w
  obtain ⟨a, ha, b, hb, hab⟩ := walk_crosses_boundary H p
    (Set.mem_iUnion.mpr ⟨v₀, a₀.property⟩) hwU
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
  let B' : V → Set W := fun z => if z = v then insert b (B v) else B z
  have hle : ∀ z, B z ⊆ B' z := by
    intro z x hx
    by_cases hz : z = v
    · subst z; simp only [B', ite_true]; exact Set.mem_insert_of_mem _ hx
    · simpa only [B', hz, ite_false] using hx
  have hB' : B' ∈ S := by
    refine ⟨fun z => (hB.1 z).trans (hle z), ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        have hsingle : (H.induce ({b} : Set W)).Preconnected := fun x y => by
          rw [Subsingleton.elim x y]
        have hh := SimpleGraph.connected_induce_union (hB.2.1 v).preconnected hsingle
          hv (show b ∈ ({b} : Set W) by simp) hab
        rw [show B' v = insert b (B v) by simp [B']]
        rw [Set.union_singleton] at hh
        exact hh
      · rw [show B' z = B z by simp [B', hz]]; exact hB.2.1 z
    · intro z t hzt
      rw [Set.disjoint_left]
      intro x hxz hxt
      by_cases hz : z = v
      · subst z
        have ht : t ≠ v := Ne.symm hzt
        simp only [B', ite_true, Set.mem_insert_iff] at hxz
        rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
        rcases hxz with rfl | hxz
        · exact hb (Set.mem_iUnion.mpr ⟨t, hxt⟩)
        · exact Set.disjoint_left.mp (hB.2.2 v t hzt) hxz hxt
      · rw [show B' z = B z by simp only [B', hz, ite_false]] at hxz
        by_cases ht : t = v
        · subst t
          simp only [B', ite_true, Set.mem_insert_iff] at hxt
          rcases hxt with rfl | hxt
          · exact hb (Set.mem_iUnion.mpr ⟨z, hxz⟩)
          · exact Set.disjoint_left.mp (hB.2.2 z v hzt) hxz hxt
        · rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
          exact Set.disjoint_left.mp (hB.2.2 z t hzt) hxz hxt
  have hstrict : (⋃ z, B z) ⊂ ⋃ z, B' z := by
    refine ⟨Set.iUnion_mono hle, fun hh => hb (hh (Set.mem_iUnion.mpr ⟨v, by simp [B']⟩))⟩
  exact (not_lt_of_ge (hmax B' hB')) (Set.ncard_lt_ncard hstrict)

omit [Fintype V] [Fintype W] [Nonempty V] in
theorem quotient (B : V → Set W)
    (hB : ∀ v, (H.induce (B v)).Connected)
    (hd : ∀ v w, v ≠ w → Disjoint (B v) (B w))
    (hcover : ∀ w, ∃ v, w ∈ B v) :
    ∃ q : W → V, Function.Surjective q ∧ (∀ w v, q w = v ↔ w ∈ B v) := by
  choose q hq using hcover
  have he (w : W) (v : V) : q w = v ↔ w ∈ B v := by
    constructor
    · intro hv; exact hv ▸ hq w
    · intro hw; by_contra hne
      exact Set.disjoint_left.mp (hd (q w) v hne) (hq w) hw
  refine ⟨q, ?_, he⟩
  intro v
  obtain ⟨w⟩ := (hB v).nonempty
  exact ⟨w.val, (he w.val v).mpr w.property⟩

end
end BranchPartition

end TopoBridge
-- Section 3: Permutation Orbits, Combinatorial Genus-0 Dart Maps, and Grid Map
-- ============================================================================

namespace PermCycles
noncomputable section
open scoped Classical

def cycleSetoid {D : Type} (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev CycleOrbit {D : Type} (π : Equiv.Perm D) : Type := Quotient (cycleSetoid π)

def toOrbit {D : Type} (π : Equiv.Perm D) (d : D) : CycleOrbit π :=
  Quotient.mk (cycleSetoid π) d

lemma toOrbit_eq_iff {D : Type} (π : Equiv.Perm D) (a b : D) :
    toOrbit π a = toOrbit π b ↔ π.SameCycle a b :=
  Quotient.eq

lemma toOrbit_apply {D : Type} (π : Equiv.Perm D) (d : D) :
    toOrbit π (π d) = toOrbit π d :=
  (toOrbit_eq_iff π (π d) d).mpr ⟨-1, by simp⟩

lemma toOrbit_zpow {D : Type} (π : Equiv.Perm D) (k : ℤ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d :=
  (toOrbit_eq_iff π _ d).mpr ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

lemma toOrbit_pow {D : Type} (π : Equiv.Perm D) (k : ℕ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d := by
  simpa using toOrbit_zpow π (k : ℤ) d

def numCycles {D : Type} (π : Equiv.Perm D) : ℕ :=
  Nat.card (CycleOrbit π)

lemma numCycles_eq_card {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles π = Fintype.card (CycleOrbit π) :=
  Nat.card_eq_fintype_card

lemma exists_pos_pow_eq {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨m, hm⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let r : ℕ := Int.natMod m (orderOf π)
  have hrm : (π ^ r) a = b := by
    have h1 : (π ^ (r : ℤ)) = π ^ m := by
      have hmod : (r : ℤ) ≡ m [ZMOD (orderOf π : ℤ)] := by
        dsimp [r]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        exact Int.mod_modEq m _
      obtain ⟨q, hq⟩ := hmod.dvd
      have hmq : m = (r : ℤ) + (orderOf π : ℤ) * q := by linarith
      rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    simpa [zpow_natCast] using congrArg (fun f : Equiv.Perm D => f a) h1 |>.trans hm
  by_cases hr : 0 < r
  · exact ⟨r, hr, hrm⟩
  · have hr0 : r = 0 := by omega
    refine ⟨orderOf π, hord, ?_⟩
    rw [pow_orderOf_eq_one]; simpa [hr0] using hrm

lemma sameCycle_iff_exists_pow {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h; obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π h; exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

lemma exists_minimal_pos_pow {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧
      ∀ j, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := exists_pos_pow_eq π h
  let k := Nat.find hex
  have hk : 0 < k ∧ (π ^ k) a = b := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hj0 hjk
  constructor
  · intro hja
    have hlt : k - j < k := by omega
    have hpos : 0 < k - j := by omega
    have hkj : (π ^ (k - j)) a = b := by
      have := hk.2
      rw [show k = (k - j) + j by omega, pow_add, Equiv.Perm.mul_apply, hja] at this
      exact this
    exact Nat.find_min hex hlt ⟨hpos, hkj⟩
  · intro hjb
    exact Nat.find_min hex hjk ⟨hj0, hjb⟩

private lemma mul_swap_pow_avoid {D : Type} (π : Equiv.Perm D) (a b x : D) (k : ℕ)
    (havoid : ∀ j, j < k → (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) :
    ((π * Equiv.swap a b) ^ k) x = (π ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((π * Equiv.swap a b) ^ k) x = (π ^ k) x :=
      ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Equiv.Perm.mul_apply, hk, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (havoid k (Nat.lt_succ_self k)).1
        (havoid k (Nat.lt_succ_self k)).2,
      ← Equiv.Perm.mul_apply, ← pow_succ']

lemma numCycles_mul_swap_of_not_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hnot : ¬ π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  let π' := π * Equiv.swap a b
  have hab : a ≠ b := fun h => hnot (h ▸ Equiv.Perm.SameCycle.refl π a)
  -- Step 1: every element in the π-orbit of a or b is in the π'-orbit of a.
  have hpow_b : ∀ k : ℕ, (π ^ k) b ≠ a := fun k hk => hnot ⟨-(k : ℤ), by
    rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have hpow_a : ∀ k : ℕ, (π ^ k) a ≠ b := fun k hk => hnot ⟨k, by simpa using hk⟩
  obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π b)
  obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π a)
  have h_a_to_b_step : ∀ j, j < kb → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' a = π b := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
  have h_a_to_b : (π' ^ kb) a = b := by
    have := h_a_to_b_step (kb - 1) (by omega)
    rw [show kb - 1 + 1 = kb by omega] at this
    exact this.trans hkb
  have h_b_to_a_step : ∀ j, j < ka → (π' ^ (j + 1)) b = (π ^ (j + 1)) a := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' b = π a := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
  have h_same_ab : π'.SameCycle a b := (sameCycle_iff_exists_pow π' a b).mpr ⟨kb, h_a_to_b⟩
  have h_orb_a : ∀ x, π.SameCycle a x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % ka)) a = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (ka * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
      conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % ka = 0
    · have hx_eq : x = a := by simpa [hm] using hmod.symm
      rw [hx_eq]
    · have hlt : k % ka < ka := Nat.mod_lt k hka0
      have hstep := h_b_to_a_step (k % ka - 1) (by omega)
      rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
      exact h_same_ab.trans ((sameCycle_iff_exists_pow π' b x).mpr ⟨k % ka, hstep⟩)
  have h_orb_b : ∀ x, π.SameCycle b x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % kb)) b = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (kb * q)) b = b := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
      conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % kb = 0
    · have : x = b := by simpa [hm] using hmod.symm
      subst this; exact h_same_ab
    · have hlt : k % kb < kb := Nat.mod_lt k hkb0
      have hstep := h_a_to_b_step (k % kb - 1) (by omega)
      rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
      exact (sameCycle_iff_exists_pow π' a x).mpr ⟨k % kb, hstep⟩
  -- Step 2: outside S_a ∪ S_b, π' agrees with π on all powers.
  have h_out_pow : ∀ x, ¬ π.SameCycle a x → ¬ π.SameCycle b x →
      ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
    intro x hxa hxb k
    apply mul_swap_pow_avoid
    intro j _
    constructor
    · intro heq; exact hxa ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    · intro heq; exact hxb ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have h_iff : ∀ x y, π'.SameCycle x y ↔
      π.SameCycle x y ∨
      ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
      · by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : π.SameCycle y x := (sameCycle_iff_exists_pow π y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow π x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : π.SameCycle a x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : π.SameCycle b x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x y).mp hxy
            exact (sameCycle_iff_exists_pow π' x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · have hx' : π'.SameCycle a x := hx.elim (h_orb_a x) (h_orb_b x)
        have hy' : π'.SameCycle a y := hy.elim (h_orb_a y) (h_orb_b y)
        exact hx'.symm.trans hy'
  -- Step 3: construct bijection between {o : CycleOrbit π // o ≠ toOrbit π b} and CycleOrbit π'.
  let f : {o : CycleOrbit π // o ≠ toOrbit π b} → CycleOrbit π' := fun o =>
    Quotient.liftOn o.1 (fun d => toOrbit π' d) (fun x y hxy =>
      (toOrbit_eq_iff π' x y).mpr ((h_iff x y).mpr (Or.inl hxy)))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨o1, ho1⟩ ⟨o2, ho2⟩ heq
      induction o1 using Quotient.ind with
      | _ x =>
        induction o2 using Quotient.ind with
        | _ y =>
          apply Subtype.ext
          have hxy := (toOrbit_eq_iff π' x y).mp heq
          rcases (h_iff x y).mp hxy with h | ⟨hx, hy⟩
          · exact (toOrbit_eq_iff π x y).mpr h
          · have hxb : ¬ π.SameCycle b x := fun h => ho1 ((toOrbit_eq_iff π x b).mpr h.symm)
            have hyb : ¬ π.SameCycle b y := fun h => ho2 ((toOrbit_eq_iff π y b).mpr h.symm)
            have hxa := hx.resolve_right hxb
            have hya := hy.resolve_right hyb
            exact (toOrbit_eq_iff π x y).mpr (hxa.symm.trans hya)
    · intro o
      induction o using Quotient.ind with
      | _ x =>
        by_cases hxb : π.SameCycle b x
        · refine ⟨⟨toOrbit π a, fun h => hnot ((toOrbit_eq_iff π a b).mp h)⟩, ?_⟩
          exact (toOrbit_eq_iff π' a x).mpr (h_orb_b x hxb)
        · refine ⟨⟨toOrbit π x, fun h => hxb ((toOrbit_eq_iff π x b).mp h).symm⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) :=
    Fintype.card_pos_iff.mpr ⟨toOrbit π a⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  dsimp only [π'] at hcard
  omega

lemma numCycles_mul_swap_of_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    numCycles π + 1 = numCycles (π * Equiv.swap a b) := by
  let π' := π * Equiv.swap a b
  have hnot : ¬ π'.SameCycle a b := by
    obtain ⟨m, hm0, hm, hm_min⟩ := exists_minimal_pos_pow π hsame.symm
    have hcycle : ∀ j, j < m → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1 : π' a = π b := by simp [π']
      rw [h1, pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).2
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).1
    have hloop : (π' ^ m) a = a := by
      have := hcycle (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this.trans hm
    intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' a b).mp h
    have hmod : (π' ^ (k % m)) a = b := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π' ^ (m * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hloop, ih]
      conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases h0 : k % m = 0
    · simp only [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod; exact hab hmod
    · have hlt : k % m < m := Nat.mod_lt k hm0
      have hs := hcycle (k % m - 1) (by omega)
      rw [show k % m - 1 + 1 = k % m by omega, hmod] at hs
      exact (hm_min (k % m) (by omega) hlt).1 hs.symm
  have h := numCycles_mul_swap_of_not_sameCycle π' hnot
  have hback : π' * Equiv.swap a b = π := by simp [π', mul_assoc]
  rwa [hback] at h

lemma numCycles_mul_swap_le {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    numCycles (π * Equiv.swap a b) ≤ numCycles π + 1 := by
  by_cases hab : a = b
  · subst hab
    have h1 : Equiv.swap a a = (1 : Equiv.Perm D) := Equiv.swap_self a
    rw [h1, mul_one]; omega
  · by_cases hs : π.SameCycle a b
    · have := numCycles_mul_swap_of_sameCycle π hab hs; omega
    · have := numCycles_mul_swap_of_not_sameCycle π hs; omega

lemma numCycles_mul_involution_le {D : Type} [Fintype D] (π α : Equiv.Perm D)
    (hα : ∀ d, α (α d) = d) :
    2 * numCycles (π * α) ≤ 2 * numCycles π + (Finset.univ.filter fun d => α d ≠ d).card := by
  generalize hk : (Finset.univ.filter fun d => α d ≠ d).card = k
  induction k using Nat.strong_induction_on generalizing α with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hα1 : α = 1 := by
        ext d
        have hmem : d ∉ Finset.univ.filter (fun d => α d ≠ d) := by
          rw [Finset.card_eq_zero.mp hk]; simp
        simpa using hmem
      simp [hα1]
    · have hne : (Finset.univ.filter fun d => α d ≠ d).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨d, hd⟩ := hne
      have hda : α d ≠ d := (Finset.mem_filter.mp hd).2
      let t := Equiv.swap d (α d)
      let α' := α * t
      have hα'_sq : ∀ x, α' (α' x) = x := by
        intro x
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t]
          · have hαx1 : α x ≠ d := fun h => hx2 (by rw [← h, hα])
            have hαx2 : α x ≠ α d := fun h => hx1 (α.injective h)
            simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hαx1 hαx2, hα]
      have hset : (Finset.univ.filter fun x => α' x ≠ x) =
          (Finset.univ.filter fun x => α x ≠ x) \ {d, α d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t, hα]
          · simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
      have hsub : ({d, α d} : Finset D) ⊆ Finset.univ.filter fun x => α x ≠ x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hda
        · rw [hα]; exact hda.symm
      have hcard2 : ({d, α d} : Finset D).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hda.symm]), Finset.card_singleton]
      have hcard' : (Finset.univ.filter fun x => α' x ≠ x).card = k - 2 := by
        rw [hset, Finset.card_sdiff_of_subset hsub, hk, hcard2]
      have h2le : 2 ≤ k := by rw [← hk, ← hcard2]; exact Finset.card_le_card hsub
      have hih := ih (k - 2) (by omega) α' hα'_sq hcard'
      have hmul : π * α = (π * α') * Equiv.swap d (α d) := by simp [α', t, mul_assoc]
      have hstep := numCycles_mul_swap_le (π * α') d (α d)
      rw [hmul]
      omega

lemma card_even_of_fpf_involution {D : Type} [Fintype D] (α : Equiv.Perm D)
    (hsq : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    2 * (Fintype.card D / 2) = Fintype.card D := by
  have heven : Even (Fintype.card D) := by
    suffices ∀ s : Finset D, (∀ x ∈ s, α x ∈ s) → Even s.card from
      this Finset.univ (fun _ _ => Finset.mem_univ _)
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hclosed
      by_cases hs : s = ∅
      · subst hs; simp
      · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        let s' := s \ {d, α d}
        have hsub : ({d, α d} : Finset D) ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hd
          · rw [Finset.mem_singleton.mp hx]; exact hclosed d hd
        have hlt : s' ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have : d ∈ s' := heq.symm ▸ hd
          simp [s'] at this
        have hcl' : ∀ x ∈ s', α x ∈ s' := by
          intro x hx
          simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          refine ⟨hclosed x hx.1, fun h => hx.2.2 (by rw [← h, hsq]),
            fun h => hx.2.1 (α.injective h)⟩
        have hev' := ih s' hlt hcl'
        have hcard2 : ({d, α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(hne d).symm]), Finset.card_singleton]
        have hcs : s'.card + 2 = s.card := by
          rw [← hcard2, Finset.card_sdiff_of_subset hsub]
          have := Finset.card_le_card hsub; omega
        rw [← hcs]
        exact hev'.add ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := heven
  omega

-- Skipping a single element x from a permutation π.
def skipElem {D : Type} (π : Equiv.Perm D) (x : D) : Equiv.Perm {d : D // d ≠ x} where
  toFun d := ⟨if π d.1 = x then π x else π d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π.injective (h.trans hxx.symm))
    · exact h⟩
  invFun d := ⟨if π⁻¹ d.1 = x then π⁻¹ x else π⁻¹ d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π⁻¹.injective (h.trans hxx.symm))
    · exact h⟩
  left_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π d.1 = x
    · simp only [h1, ite_true]
      have h2 : π⁻¹ (π x) = x := by simp
      simp only [h2, ite_true]
      exact π.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π⁻¹ (π d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]
  right_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π⁻¹ d.1 = x
    · simp only [h1, ite_true]
      have h2 : π (π⁻¹ x) = x := by simp
      simp only [h2, ite_true]
      exact π⁻¹.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π (π⁻¹ d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]

@[local simp] lemma skipElem_val {D : Type} (π : Equiv.Perm D) (x : D) (d : {d : D // d ≠ x}) :
    (skipElem π x d).1 = if π d.1 = x then π x else π d.1 := rfl

lemma skipElem_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (a b : {d : D // d ≠ x}) :
    (skipElem π x).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow (skipElem π x) a b).mp h
    suffices ∀ (n : ℕ) (u : {d : D // d ≠ x}), π.SameCycle u.1 ((skipElem π x ^ n) u).1 by
      simpa [hk] using this k a
    intro n
    induction n with
    | zero => intro u; simp [Equiv.Perm.SameCycle.refl]
    | succ n ih =>
      intro u
      rw [pow_succ, Equiv.Perm.mul_apply]
      have hstep : π.SameCycle u.1 (skipElem π x u).1 := by
        dsimp [skipElem]
        split_ifs with h1
        · exact ⟨2, by simp [pow_two, h1]⟩
        · exact ⟨1, by simp⟩
      exact hstep.trans (ih _)
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π a.1 b.1).mp h
    clear h
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      cases k with
      | zero =>
        have : a = b := Subtype.ext (by simpa using hk)
        subst this; exact Equiv.Perm.SameCycle.refl _ _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hk
        by_cases hax : π a.1 = x
        · cases k with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
            exact (b.2 (hk.symm.trans hax)).elim
          | succ k' =>
            rw [pow_succ, Equiv.Perm.mul_apply, hax] at hk
            let next : {d : D // d ≠ x} := ⟨π x, fun hxx => a.2 (π.injective (hax.trans hxx.symm))⟩
            have hstep : (skipElem π x).SameCycle a next :=
              ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
            exact hstep.trans (ih k' (by omega) next hk)
        · let next : {d : D // d ≠ x} := ⟨π a.1, hax⟩
          have hstep : (skipElem π x).SameCycle a next :=
            ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
          exact hstep.trans (ih k (by omega) next hk)

lemma numCycles_skipElem_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x ≠ x) : numCycles (skipElem π x) = numCycles π := by
  let f : CycleOrbit (skipElem π x) → CycleOrbit π := fun o =>
    Quotient.liftOn o (fun d => toOrbit π d.1) (fun a b hab =>
      (toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr ((toOrbit_eq_iff π a.1 b.1).mp heq))
    · intro o
      induction o using Quotient.ind with
      | _ d =>
        by_cases hdx : d = x
        · subst hdx
          refine ⟨toOrbit (skipElem π d) ⟨π d, hx⟩, ?_⟩
          exact toOrbit_apply π d
        · exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, rfl⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

lemma numCycles_skipElem_of_eq {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x = x) : numCycles (skipElem π x) + 1 = numCycles π := by
  let f : CycleOrbit (skipElem π x) → {o : CycleOrbit π // o ≠ toOrbit π x} := fun o =>
    Quotient.liftOn o (fun d => ⟨toOrbit π d.1, by
      intro heq
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x d.1).mp ((toOrbit_eq_iff π d.1 x).mp heq).symm
      have hfix : ∀ n : ℕ, (π ^ n) x = x := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
      exact d.2 (hk.symm.trans (hfix k))⟩) (fun a b hab =>
      Subtype.ext ((toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr
              ((toOrbit_eq_iff π a.1 b.1).mp (congrArg Subtype.val heq)))
    · rintro ⟨o, ho⟩
      induction o using Quotient.ind with
      | _ d =>
        have hdx : d ≠ x := fun h => ho (by subst h; rfl)
        exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, Subtype.ext rfl⟩
  have hc := Fintype.card_of_bijective hf
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hc
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) := Fintype.card_pos_iff.mpr ⟨toOrbit π x⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  omega

lemma numCycles_congr {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (e : D₁ ≃ D₂) (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂)
    (he : ∀ d, e (π₁ d) = π₂ (e d)) :
    numCycles π₁ = numCycles π₂ := by
  have hepow : ∀ (n : ℕ) (d : D₁), e ((π₁ ^ n) d) = (π₂ ^ n) (e d) := by
    intro n; induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, he, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hsame : ∀ a b, π₁.SameCycle a b ↔ π₂.SameCycle (e a) (e b) := by
    intro a b
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hepow k a).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hepow k a).trans hk)⟩
  let f : CycleOrbit π₁ → CycleOrbit π₂ := fun o =>
    Quotient.liftOn o (fun d => toOrbit π₂ (e d))
      (fun a b hab => (toOrbit_eq_iff π₂ _ _).mpr ((hsame a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 h
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff π₁ a b).mpr ((hsame a b).mpr ((toOrbit_eq_iff π₂ _ _).mp h))
    · intro o
      induction o using Quotient.ind with
      | _ y =>
        refine ⟨toOrbit π₁ (e.symm y), ?_⟩
        change toOrbit π₂ (e (e.symm y)) = toOrbit π₂ y
        simp
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

-- Skipping two distinct elements a, b from a permutation π.
def skipTwo {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a) :
    Equiv.Perm {x : D // x ≠ a ∧ x ≠ b} :=
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)

@[local simp] lemma skipTwo_val {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (d : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab d).1 =
      if (if π d.1 = a then π a else π d.1) = b
      then (if π b = a then π a else π b)
      else (if π d.1 = a then π a else π d.1) := by
  dsimp only [skipTwo, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [skipElem_val]
  by_cases h : (if π d.1 = a then π a else π d.1) = b
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ = ⟨b, hab⟩ := Subtype.ext (by rw [skipElem_val]; exact h)
    rw [if_pos h', if_pos h, skipElem_val]
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ ≠ ⟨b, hab⟩ := fun heq =>
      h (by have := congrArg Subtype.val heq; rwa [skipElem_val] at this)
    rw [if_neg h', if_neg h, skipElem_val]

lemma skipTwo_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (u v : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab).SameCycle u v ↔ π.SameCycle u.1 v.1 := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpow : ∀ (n : ℕ) (x : {x : D // x ≠ a ∧ x ≠ b}),
      e (((skipTwo π a b hab) ^ n) x) = ((skipElem (skipElem π a) ⟨b, hab⟩) ^ n) (e x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) _) = _
      simp
  have h1 : (skipTwo π a b hab).SameCycle u v ↔
      (skipElem (skipElem π a) ⟨b, hab⟩).SameCycle (e u) (e v) := by
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hpow k u).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hpow k u).trans hk)⟩
  rw [h1, skipElem_sameCycle_iff, skipElem_sameCycle_iff]
  rfl

lemma numCycles_skipTwo_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (ha : π a ≠ a) (hb : skipElem π a ⟨b, hab⟩ ≠ ⟨b, hab⟩) :
    numCycles (skipTwo π a b hab) = numCycles π := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : numCycles (skipTwo π a b hab) = numCycles (skipElem (skipElem π a) ⟨b, hab⟩) :=
    numCycles_congr e _ _ (fun x => by
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) x) = _; simp)
  rw [h1, numCycles_skipElem_of_ne _ _ hb, numCycles_skipElem_of_ne _ _ ha]

-- Insert `none` immediately before `some target` in π.
def insertBefore {D : Type} (π : Equiv.Perm D) (t : D) : Equiv.Perm (Option D) where
  toFun
    | none => some t
    | some d => if π d = t then none else some (π d)
  invFun
    | none => some (π⁻¹ t)
    | some d => if d = t then none else some (π⁻¹ d)
  left_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : π d = t
      · rw [if_pos h]; exact congrArg some (π.injective (by simp [h]))
      · rw [if_neg h]; simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : d = t
      · subst h; simp
      · rw [if_neg h]; simp [h]

lemma numCycles_insertBefore {D : Type} [Fintype D] (π : Equiv.Perm D) (t : D) :
    numCycles (insertBefore π t) = numCycles π := by
  have hne : insertBefore π t none ≠ none := by simp [insertBefore]
  rw [← numCycles_skipElem_of_ne (insertBefore π t) none hne]
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  apply numCycles_congr e (skipElem (insertBefore π t) none) π
  rintro ⟨o, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some d =>
    by_cases h1 : π d = t <;> simp [e, skipElem, insertBefore, h1]

-- Extend π to `Option D` by fixing `none`.
def extendFix {D : Type} (π : Equiv.Perm D) : Equiv.Perm (Option D) where
  toFun
    | none => none
    | some d => some (π d)
  invFun
    | none => none
    | some d => some (π⁻¹ d)
  left_inv o := by cases o <;> simp
  right_inv o := by cases o <;> simp

lemma numCycles_extendFix {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles (extendFix π) = numCycles π + 1 := by
  have heq : extendFix π none = none := rfl
  have h1 := numCycles_skipElem_of_eq (extendFix π) none heq
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  have h2 : numCycles (skipElem (extendFix π) none) = numCycles π := by
    apply numCycles_congr e (skipElem (extendFix π) none) π
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some d => simp [e, skipElem, extendFix]
  rw [h2] at h1
  exact h1.symm

end
end PermCycles

open PermCycles

-- Combinatorial DartMap structure.
structure DartMap (D : Type) where
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_sq : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} (M : DartMap D)

def φ : Equiv.Perm D := M.σ * M.α

abbrev Vert : Type := CycleOrbit M.σ
abbrev Face : Type := CycleOrbit M.φ

def src (d : D) : M.Vert := toOrbit M.σ d
def dst (d : D) : M.Vert := M.src (M.α d)
def face (d : D) : M.Face := toOrbit M.φ d

def V : ℕ := numCycles M.σ
def F : ℕ := numCycles M.φ
def E : ℕ := let _ := M; Nat.card D / 2

lemma α_inv : M.α⁻¹ = M.α := by
  ext d; exact M.α.injective (by simp [M.α_sq])

lemma src_σ (d : D) : M.src (M.σ d) = M.src d := toOrbit_apply M.σ d

lemma face_φ (d : D) : M.face (M.φ d) = M.face d := toOrbit_apply M.φ d

lemma face_α (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [φ, M.α_sq]
  rw [← h, M.face_φ]

def graph : SimpleGraph M.Vert where
  Adj u v := u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.dst d = v
  symm := ⟨by
    rintro u v ⟨hne, d, h1, h2⟩
    exact ⟨hne.symm, M.α d, h2, by simpa [dst, M.α_sq] using h1⟩⟩
  loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩

def IsConnected : Prop := Nonempty D ∧ M.graph.Connected

def IsGenusZero : Prop := M.IsConnected ∧ M.V + M.F = M.E + 2

def IsSimple : Prop :=
  (∀ d : D, M.src d ≠ M.dst d) ∧
  (∀ d e : D, M.src d = M.src e → M.dst d = M.dst e → d = e)

def IsTriangulation : Prop :=
  M.IsGenusZero ∧ M.IsSimple ∧ (∀ d : D, (M.φ ^ 3) d = d)

variable [Fintype D]

lemma two_mul_E : 2 * M.E = Fintype.card D := by
  rw [E, Nat.card_eq_fintype_card]
  exact card_even_of_fpf_involution M.α M.α_sq M.α_ne

omit [Fintype D] in
lemma adj_src_dst_of_ne {d : D} (h : M.src d ≠ M.dst d) : M.graph.Adj (M.src d) (M.dst d) :=
  ⟨h, d, rfl, rfl⟩

omit [Fintype D] in
lemma reachable_src_dst (d : D) : M.graph.Reachable (M.src d) (M.dst d) := by
  by_cases h : M.src d = M.dst d
  · rw [h]
  · exact (M.adj_src_dst_of_ne h).reachable

-- Contracting a non-loop edge {d, α d} when card D >= 4.
def contractEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma contractEdge_card (d : D) :
    Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} + 2 = Fintype.card D := by
  have hsub : ({d, M.α d} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
  have hcard2 : ({d, M.α d} : Finset D).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
  have heq : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} =
      (Finset.univ \ ({d, M.α d} : Finset D)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [not_or]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard2]
  have hle : 2 ≤ Fintype.card D := by
    rw [← hcard2, ← Finset.card_univ]; exact Finset.card_le_card hsub
  omega

lemma contractEdge_E (d : D) : (M.contractEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.contractEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

-- Explicit formula for φ of contractEdge: it is just skipping d and α d in M.φ!
omit [Fintype D] in
lemma contractEdge_φ_eq (d : D) :
    (M.contractEdge d).φ = skipTwo M.φ d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hαx_ne_d : M.α x ≠ d := fun h => hxαd (M.α.injective (h.trans (M.α_sq d).symm))
  have hαx_ne_αd : M.α x ≠ M.α d := fun h => hxd (M.α.injective h)
  have hσ1_αx : (M.σ * Equiv.swap d (M.α d)) (M.α x) = M.φ x := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hαx_ne_d hαx_ne_αd]
  have hσ1_d : (M.σ * Equiv.swap d (M.α d)) d = M.φ d := by simp [φ]
  have hσ1_αd : (M.σ * Equiv.swap d (M.α d)) (M.α d) = M.φ (M.α d) := by simp [φ, M.α_sq]
  change ((skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d))
    ((M.contractEdge d).α ⟨x, hxd, hxαd⟩)).1 = (skipTwo M.φ d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  change (if (if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = M.α d
    then if (M.σ * Equiv.swap d (M.α d)) (M.α d) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α d)
    else if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = _
  simp only [hσ1_αx, hσ1_d, hσ1_αd]

lemma fix_orbit_unique {D : Type} [Fintype D] (π : Equiv.Perm D) {d x : D}
    (hfix : π d = d) (hs : π.SameCycle d x) : x = d := by
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π d x).mp hs
  have hpow : ∀ n : ℕ, (π ^ n) d = d := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  exact hk.symm.trans (hpow k)

lemma contractEdge_not_isolated (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    ¬ (M.σ (M.α d) = M.α d ∧ M.σ d = d) := by
  rintro ⟨h1, h2⟩
  have hcard' := M.contractEdge_card d
  have hne' : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨x, hxd, hxαd⟩⟩ := hne'
  have hclosed' : ∀ {a b : M.Vert}, M.graph.Walk a b →
      (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u z _ hadj _ ih =>
      intro hu
      apply ih
      rcases hadj with ⟨_, e, heu, hez⟩
      rcases hu with rfl | rfl
      · have hed : e = d := fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d e).mp heu.symm)
        subst hed; exact Or.inr hez.symm
      · have hed : e = M.α d := fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
        subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
  obtain ⟨w⟩ := hconn.2 (M.src d) (M.src x)
  rcases hclosed' w (Or.inl rfl) with hx1 | hx2
  · exact hxd (fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d x).mp hx1.symm))
  · exact hxαd (fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) x).mp hx2.symm))

-- The canonical surjection M.Vert → (M.contractEdge d).Vert when contracting non-loop d with card D >= 4.
lemma contractEdge_sameCycle_iff (d : D) (hne : M.src d ≠ M.dst d)
    (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.contractEdge d).σ.SameCycle a b ↔
      M.σ.SameCycle a.1 b.1 ∨
      ((M.σ.SameCycle d a.1 ∨ M.σ.SameCycle (M.α d) a.1) ∧
       (M.σ.SameCycle d b.1 ∨ M.σ.SameCycle (M.α d) b.1)) := by
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  change (skipTwo σ₁ d (M.α d) (M.α_ne d)).SameCycle a b ↔ _
  rw [skipTwo_sameCycle_iff]
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hswap_iff : ∀ x y : D, σ₁.SameCycle x y ↔
      M.σ.SameCycle x y ∨
      ((M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x) ∧
       (M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y)) := by
    have hpow_b : ∀ k : ℕ, (M.σ ^ k) (M.α d) ≠ d := fun k hk =>
      hnot_same (Equiv.Perm.SameCycle.symm ⟨k, by simpa using hk⟩)
    have hpow_a : ∀ k : ℕ, (M.σ ^ k) d ≠ M.α d := fun k hk => hnot_same ⟨k, by simpa using hk⟩
    obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ (M.α d))
    obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ d)
    have h_a_to_b_step : ∀ j, j < kb → (σ₁ ^ (j + 1)) d = (M.σ ^ (j + 1)) (M.α d) := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ d = M.σ (M.α d) := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
    have h_a_to_b : (σ₁ ^ kb) d = M.α d := by
      have := h_a_to_b_step (kb - 1) (by omega)
      rw [show kb - 1 + 1 = kb by omega] at this
      exact this.trans hkb
    have h_b_to_a_step : ∀ j, j < ka → (σ₁ ^ (j + 1)) (M.α d) = (M.σ ^ (j + 1)) d := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ (M.α d) = M.σ d := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
    have h_same_ab : σ₁.SameCycle d (M.α d) := (sameCycle_iff_exists_pow σ₁ d (M.α d)).mpr ⟨kb, h_a_to_b⟩
    have h_orb_a : ∀ x, M.σ.SameCycle d x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % ka)) d = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (ka * q)) d = d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
        conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % ka = 0
      · have hx_eq : x = d := by simpa [hm] using hmod.symm
        rw [hx_eq]
      · have hlt : k % ka < ka := Nat.mod_lt k hka0
        have hstep := h_b_to_a_step (k % ka - 1) (by omega)
        rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
        exact h_same_ab.trans ((sameCycle_iff_exists_pow σ₁ (M.α d) x).mpr ⟨k % ka, hstep⟩)
    have h_orb_b : ∀ x, M.σ.SameCycle (M.α d) x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % kb)) (M.α d) = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (kb * q)) (M.α d) = M.α d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
        conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % kb = 0
      · have : x = M.α d := by simpa [hm] using hmod.symm
        subst this; exact h_same_ab
      · have hlt : k % kb < kb := Nat.mod_lt k hkb0
        have hstep := h_a_to_b_step (k % kb - 1) (by omega)
        rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
        exact (sameCycle_iff_exists_pow σ₁ d x).mpr ⟨k % kb, hstep⟩
    have h_out_pow : ∀ x, ¬ M.σ.SameCycle d x → ¬ M.σ.SameCycle (M.α d) x →
        ∀ k : ℕ, (σ₁ ^ k) x = (M.σ ^ k) x := by
      intro x hxa hxb k
      apply mul_swap_pow_avoid
      intro j _
      constructor
      · intro heq; exact hxa ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
      · intro heq; exact hxb ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    intro x y
    constructor
    · intro hxy
      by_cases hx : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x
      · by_cases hy : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : M.σ.SameCycle y x := (sameCycle_iff_exists_pow M.σ y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow M.σ x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : M.σ.SameCycle d x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : M.σ.SameCycle (M.α d) x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp hxy
            exact (sameCycle_iff_exists_pow σ₁ x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · exact (hx.elim (h_orb_a x) (h_orb_b x)).symm.trans (hy.elim (h_orb_a y) (h_orb_b y))
  exact hswap_iff a.1 b.1

lemma contractEdge_properties (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    (M.contractEdge d).IsConnected ∧
    (M.contractEdge d).V + 1 = M.V ∧
    (M.contractEdge d).F = M.F ∧
    (M.contractEdge d).E + 1 = M.E ∧
    ∃ (q : M.Vert → (M.contractEdge d).Vert),
      Function.Surjective q ∧
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x) ∧
      (∀ u v : M.Vert, q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d)) := by
  have hE := M.contractEdge_E d
  have hnot_iso := M.contractEdge_not_isolated d hconn hne hcard
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  let σ₂ := skipElem σ₁ d
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hV1 : numCycles σ₁ + 1 = M.V := numCycles_mul_swap_of_not_sameCycle M.σ hnot_same
  have hσ1_d : σ₁ d ≠ d := by
    intro h; have : M.σ (M.α d) = d := by simpa [σ₁] using h
    exact hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using this⟩)
  have hσ2_αd : skipElem σ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [σ₁] using hval, by simpa [σ₁] using hif⟩
    · exact hnot_same ⟨1, by simpa [σ₁] using hval⟩
  have hV_eq : (M.contractEdge d).V = numCycles σ₁ :=
    numCycles_skipTwo_of_ne σ₁ d (M.α d) (M.α_ne d) hσ1_d hσ2_αd
  have hV : (M.contractEdge d).V + 1 = M.V := by omega
  -- Faces count: M.φ skips d and α d, neither is a fixed point or 2-cycle of M.φ!
  have hφd_ne_d : M.φ d ≠ d := by
    intro h; apply hne
    have : M.src (M.σ (M.α d)) = M.src d := congrArg M.src h
    rw [M.src_σ] at this
    exact this.symm
  have hφ2_αd : skipElem M.φ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [φ] using hval, by simpa [φ, M.α_sq] using hif⟩
    · exact hnot_same ⟨1, by simpa [φ, M.α_sq] using hval⟩
  have hF : (M.contractEdge d).F = M.F := by
    change numCycles (M.contractEdge d).φ = numCycles M.φ
    rw [M.contractEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne M.φ d (M.α d) (M.α_ne d) hφd_ne_d hφ2_αd
  -- Construct witness dart w0 ∈ {x // x ≠ d ∧ x ≠ α d} in the merged orbit of d and α d.
  have hw0_ex : ∃ w : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src w.1 = M.src d ∨ M.src w.1 = M.dst d := by
    by_cases h1 : M.σ d ≠ d
    · refine ⟨⟨M.σ d, h1, fun h => hnot_same ⟨1, by simpa using h⟩⟩, Or.inl (M.src_σ d)⟩
    · push Not at h1
      have h2 : M.σ (M.α d) ≠ M.α d := fun h => hnot_iso ⟨h, h1⟩
      refine ⟨⟨M.σ (M.α d), fun h => hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h⟩), h2⟩,
        Or.inr (M.src_σ (M.α d))⟩
  obtain ⟨w₀, hw₀⟩ := hw0_ex
  let q : M.Vert → (M.contractEdge d).Vert := fun u =>
    if u = M.src d ∨ u = M.dst d then (M.contractEdge d).src w₀
    else
      Quotient.liftOn u (fun x =>
        if h : x ≠ d ∧ x ≠ M.α d then (M.contractEdge d).src ⟨x, h⟩ else (M.contractEdge d).src w₀)
        (fun x y hxy => by
          split_ifs with hx hy hy
          · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inl hxy))
          · push Not at hy
            have h1 : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x := by
              rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
              · exact Or.inl hxy.symm
              · exact Or.inr hxy.symm
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h1, h2⟩))
          · push Not at hx
            have h1 : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y := by
              rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
              · exact Or.inl hxy
              · exact Or.inr hxy
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h2, h1⟩))
          · rfl)
  have hq_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x := by
    intro x
    dsimp [q]
    split_ifs with h
    · apply (toOrbit_eq_iff _ _ _).mpr
      rw [M.contractEdge_sameCycle_iff d hne]
      right
      constructor
      · rcases hw₀ with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
      · rcases h with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
    · change (if h : x.1 ≠ d ∧ x.1 ≠ M.α d then (M.contractEdge d).src ⟨x.1, h⟩
        else (M.contractEdge d).src w₀) = (M.contractEdge d).src x
      simp [x.2]
  have hq_surj : Function.Surjective q := by
    intro v
    induction v using Quotient.ind with
    | _ x => exact ⟨M.src x.1, hq_src x⟩
  have hq_eq : ∀ u v : M.Vert,
      q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d) := by
    intro u v
    induction u using Quotient.ind with
    | _ x =>
      induction v using Quotient.ind with
      | _ y =>
        change q (M.src x) = q (M.src y) ↔
          M.src x = M.src y ∨ (M.src x = M.src d ∧ M.src y = M.dst d) ∨ (M.src x = M.dst d ∧ M.src y = M.src d)
        have hq_merged : ∀ z : D, M.src z = M.src d ∨ M.src z = M.dst d →
            q (M.src z) = (M.contractEdge d).src w₀ := fun z hz => by simp [q, hz]
        by_cases hx : M.src x = M.src d ∨ M.src x = M.dst d
        · by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_merged x hx, hq_merged y hy]
            constructor
            · intro _; rcases hx with h1 | h1 <;> rcases hy with h2 | h2
              · exact Or.inl (h1.trans h2.symm)
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h1, h2⟩)
              · exact Or.inl (h1.trans h2.symm)
            · intro _; rfl
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_merged x hx, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne w₀ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨_, h2 | h2⟩
              · rcases hw₀ with h' | h'
                · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
                · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
              · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
              · rcases hx with h1 | h1
                · exact (hy.1 (h.symm.trans h1)).elim
                · exact (hy.2 (h.symm.trans h1)).elim
              · exact (hy.2 h2).elim
              · exact (hy.1 h2).elim
        · push Not at hx
          have hx_ne : x ≠ d ∧ x ≠ M.α d :=
            ⟨fun h => hx.1 (by subst h; rfl), fun h => hx.2 (by subst h; rfl)⟩
          by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_src ⟨x, hx_ne⟩, hq_merged y hy]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ w₀).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · rcases hw₀ with h' | h'
                · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
                · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · rcases hy with h2 | h2
                · exact (hx.1 (h.trans h2)).elim
                · exact (hx.2 (h.trans h2)).elim
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_src ⟨x, hx_ne⟩, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mpr h1)
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr
                  (Or.inl ((toOrbit_eq_iff M.σ _ _).mp h)))
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
  -- Connectedness of M.contractEdge d
  have hconn' : (M.contractEdge d).IsConnected := by
    have : Nonempty (M.contractEdge d).Vert := ⟨(M.contractEdge d).src w₀⟩
    refine ⟨⟨w₀⟩, ⟨?_⟩⟩
    intro u' v'
    obtain ⟨u, rfl⟩ := hq_surj u'
    obtain ⟨v, rfl⟩ := hq_surj v'
    obtain ⟨w⟩ := hconn.2 u v
    induction w with
    | nil => exact .rfl
    | @cons a b _ hadj _ ih =>
      have hab : (M.contractEdge d).graph.Reachable (q a) (q b) := by
        by_cases hqa : q a = q b
        · rw [hqa]
        · rcases hadj with ⟨_, x, hxa, hxb⟩
          have hx_ne : x ≠ d ∧ x ≠ M.α d := by
            constructor
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inl ⟨hxa.symm, hxb.symm⟩)))
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inr ⟨by simpa [dst] using hxa.symm,
                by simpa [dst, M.α_sq] using hxb.symm⟩)))
          have ha' : (M.contractEdge d).src ⟨x, hx_ne⟩ = q a := (hq_src ⟨x, hx_ne⟩).symm.trans (congrArg q hxa)
          have hb' : (M.contractEdge d).dst ⟨x, hx_ne⟩ = q b := by
            have hα : (M.contractEdge d).α ⟨x, hx_ne⟩ = ⟨M.α x,
                ⟨fun h => hx_ne.2 (M.α.injective (h.trans (M.α_sq d).symm)),
                 fun h => hx_ne.1 (M.α.injective h)⟩⟩ := rfl
            change (M.contractEdge d).src ((M.contractEdge d).α ⟨x, hx_ne⟩) = q b
            rw [hα, ← hq_src]
            exact congrArg q hxb
          exact SimpleGraph.Adj.reachable ⟨hqa, ⟨x, hx_ne⟩, ha', hb'⟩
      exact hab.trans ih
  exact ⟨hconn', hV, hF, hE, q, hq_surj, hq_src, hq_eq⟩

-- Euler upper bound: EVERY connected dart map satisfies V + F <= E + 2!
theorem euler_le_two (hconn : M.IsConnected) : M.V + M.F ≤ M.E + 2 := by
  generalize hn : M.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hn1 : n ≤ 1
    · have h1 : 2 * M.F ≤ 2 * M.V + (Finset.univ.filter fun d => M.α d ≠ d).card :=
        numCycles_mul_involution_le M.σ M.α M.α_sq
      have hfilt : (Finset.univ.filter fun d => M.α d ≠ d).card = Fintype.card D := by
        rw [Finset.filter_true_of_mem (fun d _ => M.α_ne d), Finset.card_univ]
      have h2E := M.two_mul_E
      rw [hfilt] at h1
      omega
    · have h2V : 2 ≤ M.V := by omega
      -- Since M.V >= 2 and M is connected, there exists a non-loop dart d.
      obtain ⟨d₀⟩ := hconn.1
      have hex_other : ∃ v : M.Vert, v ≠ M.src d₀ := by
        by_contra hall
        push Not at hall
        have hle1 : M.V ≤ 1 := by
          dsimp [V, numCycles]
          have : Fintype.card M.Vert ≤ Fintype.card ({M.src d₀} : Set M.Vert) :=
            Fintype.card_le_of_injective (fun v => ⟨v, hall v⟩) (fun a b h => congrArg Subtype.val h)
          simpa using this
        omega
      obtain ⟨v, hv⟩ := hex_other
      obtain ⟨w⟩ := hconn.2 (M.src d₀) v
      have hex_adj : ∃ d : D, M.src d ≠ M.dst d := by
        cases w with
        | nil => exact (hv rfl).elim
        | @cons _ b _ hadj _ =>
          rcases hadj with ⟨hne, d, h1, h2⟩
          exact ⟨d, by rw [h1, h2]; exact hne⟩
      obtain ⟨d, hne⟩ := hex_adj
      have h2E := M.two_mul_E
      have hcard_ge2 : 2 ≤ Fintype.card D := by
        have : ({d, M.α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
        rw [← this]; exact Finset.card_le_univ _
      by_cases hcard4 : 4 ≤ Fintype.card D
      · obtain ⟨hconn', hV', hF', hE', _⟩ := M.contractEdge_properties d hconn hne hcard4
        have hih := ih (M.contractEdge d).V (by omega) (M.contractEdge d) hconn' rfl
        omega
      · -- card D = 2, so E = 1, V = 2, F <= 2, in fact D = {d, α d}, φ d = α d, F = 1!
        have hcard2 : Fintype.card D = 2 := by omega
        have hE1 : M.E = 1 := by omega
        have hall2 : ∀ x : D, x = d ∨ x = M.α d := by
          intro x
          by_contra hx
          push Not at hx
          have h3 : ({d, M.α d, x} : Finset D).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hx.2.symm]
            · simp [(M.α_ne d).symm, hx.1.symm]
          have := Finset.card_le_univ ({d, M.α d, x} : Finset D)
          omega
        have hσ_fix : M.σ d = d := by
          rcases hall2 (M.σ d) with h | h
          · exact h
          · exact (hne ((M.src_σ d).symm.trans (congrArg M.src h))).elim
        have hσα_fix : M.σ (M.α d) = M.α d := by
          rcases hall2 (M.σ (M.α d)) with h | h
          · exact (hne ((congrArg M.src h).symm.trans (M.src_σ (M.α d)))).elim
          · exact h
        have hφ_swap : M.φ d = M.α d := by simp [φ, hσα_fix]
        have hF1 : M.F ≤ 1 := by
          have hallF : ∀ f : M.Face, f = M.face d := by
            intro f
            induction f using Quotient.ind with
            | _ x =>
              rcases hall2 x with rfl | rfl
              · rfl
              · rw [← hφ_swap]; exact M.face_φ d
          have : Fintype.card M.Face ≤ Fintype.card ({M.face d} : Set M.Face) :=
            Fintype.card_le_of_injective (fun f => ⟨f, hallF f⟩) (fun a b h => congrArg Subtype.val h)
          rw [F, numCycles_eq_card]; simpa using this
        have hV2 : M.V ≤ 2 := by
          rw [V, numCycles_eq_card]
          have : Fintype.card M.Vert ≤ Fintype.card D :=
            Fintype.card_le_of_surjective M.src (fun v => by induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
          dsimp only [Vert] at this
          omega
        omega

-- Deleting an edge {d, α d} (preserving connectivity when non-bridge).
def deleteEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo M.σ d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma deleteEdge_E (d : D) : (M.deleteEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.deleteEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

omit [Fintype D] in
lemma deleteEdge_φ_eq (d : D) :
    (M.deleteEdge d).φ = skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hφ1_x : (M.φ * Equiv.swap d (M.α d)) x = M.σ (M.α x) := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hxd hxαd]
  have hφ1_d : (M.φ * Equiv.swap d (M.α d)) d = M.σ d := by simp [φ, M.α_sq]
  have hφ1_αd : (M.φ * Equiv.swap d (M.α d)) (M.α d) = M.σ (M.α d) := by simp [φ]
  change ((skipTwo M.σ d (M.α d) (M.α_ne d)) ((M.deleteEdge d).α ⟨x, hxd, hxαd⟩)).1 =
    (skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  simp only [hφ1_x, hφ1_d, hφ1_αd]
  rfl

lemma deleteEdge_sameCycle_σ (d : D) (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.deleteEdge d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 :=
  skipTwo_sameCycle_iff M.σ d (M.α d) (M.α_ne d) a b

-- Deleting a redundant edge (self-loop or parallel edge) preserves genus 0, vertices, and underlying simple graph!
lemma deleteEdge_redundant (d : D) (hg0 : M.IsGenusZero)
    (hkeep : M.src d = M.dst d ∨ ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d)
    (hV2 : 2 ≤ M.V) :
    (M.deleteEdge d).IsGenusZero ∧
    ∃ (ι : (M.deleteEdge d).Vert ≃ M.Vert),
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1) ∧
      (∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v)) := by
  have hE := M.deleteEdge_E d
  -- Every vertex still has a surviving dart in D \ {d, α d}!
  have hsurv : ∀ u : M.Vert, ∃ x : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src x.1 = u := by
    intro u
    induction u using Quotient.ind with
    | _ y =>
      by_cases hy : y ≠ d ∧ y ≠ M.α d
      · exact ⟨⟨y, hy⟩, rfl⟩
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · -- Self-loop: M.src d = M.dst d. Since M.V >= 2 and M is connected, M.src d has a neighbor!
          have hex : ∃ v : M.Vert, v ≠ M.src d := by
            by_contra hall; push Not at hall
            have : M.V ≤ 1 := by
              dsimp [V, numCycles]
              have hle := Fintype.card_le_of_injective
                (fun v : M.Vert => (⟨v, hall v⟩ : ({M.src d} : Set M.Vert)))
                (fun a b h => congrArg Subtype.val h)
              simpa using hle
            omega
          obtain ⟨v, hv⟩ := hex
          obtain ⟨w⟩ := hg0.1.2 (M.src d) v
          have hex_e : ∃ e : D, M.src e = M.src d ∧ M.dst e ≠ M.src d := by
            cases w with
            | nil => exact (hv rfl).elim
            | @cons _ b _ hadj _ =>
              rcases hadj with ⟨hne, e, he1, he2⟩
              exact ⟨e, he1, he2.symm ▸ hne.symm⟩
          obtain ⟨e, hes, het⟩ := hex_e
          have hed : e ≠ d := fun h => het (by subst h; exact hloop.symm)
          have heαd : e ≠ M.α d := fun h => het (by subst h; simp [dst, M.α_sq])
          refine ⟨⟨e, hed, heαd⟩, ?_⟩
          rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact hes
          · exact hes.trans hloop
        · rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact ⟨⟨e, hed, heαd⟩, hes⟩
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, het⟩
  -- Build bijection ι : (M.deleteEdge d).Vert ≃ M.Vert
  let f : (M.deleteEdge d).Vert → M.Vert := fun u =>
    Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
      (toOrbit_eq_iff M.σ a.1 b.1).mpr ((M.deleteEdge_sameCycle_σ d a b).mp hab))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr
            ((M.deleteEdge_sameCycle_σ d a b).mpr ((toOrbit_eq_iff M.σ a.1 b.1).mp h))
    · intro u
      obtain ⟨x, hx⟩ := hsurv u
      exact ⟨(M.deleteEdge d).src x, hx⟩
  let ι : (M.deleteEdge d).Vert ≃ M.Vert := Equiv.ofBijective f hf_bij
  have hι_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1 := fun _ => rfl
  have hι_adj : ∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, x, rfl, rfl⟩
      exact ⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩
    · rintro ⟨hne, x, h1, h2⟩
      refine ⟨fun h => hne (congrArg ι h), ?_⟩
      by_cases hx : x ≠ d ∧ x ≠ M.α d
      · refine ⟨⟨x, hx⟩, ι.injective (by simpa [hι_src] using h1),
          ι.injective ?_⟩
        change M.src (M.α x) = ι v
        exact h2
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · exfalso
          rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · exact hne (h1.symm.trans (hloop.trans h2))
          · have h2' : M.src d = ι v := by simpa [dst, M.α_sq] using h2
            exact hne (h1.symm.trans (hloop.symm.trans h2'))
        · rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · refine ⟨⟨e, hed, heαd⟩, ι.injective (by simpa [hι_src] using hes.trans h1),
              ι.injective ?_⟩
            change M.src (M.α e) = ι v
            exact het.trans h2
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, ?_, ?_⟩
            · exact ι.injective (by change M.src (M.α e) = ι u; exact het.trans h1)
            · apply ι.injective
              change M.src (M.α (M.α e)) = ι v
              rw [M.α_sq]
              exact hes.trans (by simpa [dst, M.α_sq] using h2)
  have hV_eq : (M.deleteEdge d).V = M.V := by
    dsimp only [V]; rw [numCycles_eq_card, numCycles_eq_card]; exact Fintype.card_congr ι
  have hne_D : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := by
    obtain ⟨d₀⟩ := hg0.1.1
    obtain ⟨x, _⟩ := hsurv (M.src d₀)
    exact ⟨x⟩
  have hconn' : (M.deleteEdge d).IsConnected := by
    refine ⟨hne_D, ?_⟩
    let iso : (M.deleteEdge d).graph ≃g M.graph := ⟨ι, fun {a b} => (hι_adj a b).symm⟩
    exact iso.connected_iff.mpr hg0.1.2
  -- Now prove F' = F - 1 using deleteEdge_φ_eq + euler_le_two!
  have hle2 := (M.deleteEdge d).euler_le_two hconn'
  let φ₁ := M.φ * Equiv.swap d (M.α d)
  have hσd_ne : M.σ d ≠ d := by
    intro h
    obtain ⟨⟨x, hxd, _⟩, hx⟩ := hsurv (M.src d)
    exact hxd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ d x).mp hx.symm))
  have hσαd_ne : M.σ (M.α d) ≠ M.α d := by
    intro h
    obtain ⟨⟨x, _, hxαd⟩, hx⟩ := hsurv (M.dst d)
    exact hxαd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ (M.α d) x).mp hx.symm))
  have hφ1_d : φ₁ d ≠ d := by simpa [φ₁, φ, M.α_sq] using hσd_ne
  have hφ2_αd : skipElem φ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · have h1 : M.σ (M.α d) = d := by simpa [φ₁, φ] using hif
      have h2 : M.σ d = M.α d := by simpa [φ₁, φ, M.α_sq] using hval
      obtain ⟨⟨x, hxd, hxαd⟩, hx⟩ := hsurv (M.src d)
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ d x).mp ((toOrbit_eq_iff M.σ d x).mp hx.symm)
      have h2orb : ∀ n : ℕ, (M.σ ^ n) d = d ∨ (M.σ ^ n) d = M.α d := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h' | h'
          · rw [h', h2]; exact Or.inr rfl
          · rw [h', h1]; exact Or.inl rfl
      rcases h2orb k with h' | h'
      · exact hxd (hk.symm.trans h')
      · exact hxαd (hk.symm.trans h')
    · exact hσαd_ne (by simpa [φ₁, φ] using hval)
  have hF_eq_φ1 : (M.deleteEdge d).F = numCycles φ₁ := by
    change numCycles (M.deleteEdge d).φ = numCycles φ₁
    rw [M.deleteEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne φ₁ d (M.α d) (M.α_ne d) hφ1_d hφ2_αd
  have hF_eq : (M.deleteEdge d).F + 1 = M.F := by
    have hg0_eq := hg0.2
    dsimp only [φ₁] at hF_eq_φ1
    dsimp only [F] at hF_eq_φ1 hg0_eq hle2 ⊢
    by_cases hsame : M.φ.SameCycle d (M.α d)
    · have hinc := numCycles_mul_swap_of_sameCycle M.φ (M.α_ne d).symm hsame
      omega
    · have hdec := numCycles_mul_swap_of_not_sameCycle M.φ hsame
      omega
  have hg0' : (M.deleteEdge d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have := hg0.2
    omega
  exact ⟨hg0', ι, hι_src, hι_adj⟩

-- Adding a new leaf vertex (attached at corner before d in M.σ).
-- D' = Option (Option D):
--   none       = dart from new leaf vertex w to M.src d
--   some none  = dart from M.src d to new leaf vertex w (inserted right before d in σ!)
--   some (some x) = old dart x
def addLeaf (d : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := extendFix (insertBefore M.σ d)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

-- Adding a chord between corner before d1 and corner before d2 (same face, d1 ≠ d2).
-- D' = Option (Option D):
--   none       = dart inserted right before d2 (at src d2 -> src d1)
--   some none  = dart inserted right before d1 (at src d1 -> src d2)
--   some (some x) = old dart x
def addChord (d₁ d₂ : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := insertBefore (insertBefore M.σ d₁) (some d₂)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

end
end DartMap

-- ============================================================================
-- Section 3B: Explicit Genus-0 Dart Map for the Rectangular Grid (n, m >= 1)
-- ============================================================================

namespace GridDartMap
noncomputable section
open scoped Classical

abbrev GridEdge (n m : ℕ) : Type := (Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m)
abbrev GridDart (n m : ℕ) : Type := Bool × GridEdge n m

-- Direction convention (CW): East = 0, South = 1, West = 2, North = 3.
-- (false, inl (i, j)) = East  from (i, j) to (i+1, j)
-- (true,  inl (i, j)) = West  from (i+1, j) to (i, j)
-- (false, inr (i, j)) = North from (i, j) to (i, j+1)
-- (true,  inr (i, j)) = South from (i, j+1) to (i, j)

def gridSrc {n m : ℕ} : GridDart n m → Fin (n + 1) × Fin (m + 1)
  | (false, .inl (i, j)) => (i.castSucc, j)
  | (true,  .inl (i, j)) => (i.succ, j)
  | (false, .inr (i, j)) => (i, j.castSucc)
  | (true,  .inr (i, j)) => (i, j.succ)

def gridDir {n m : ℕ} : GridDart n m → Fin 4
  | (false, .inl _) => 0 -- East
  | (true,  .inr _) => 1 -- South
  | (true,  .inl _) => 2 -- West
  | (false, .inr _) => 3 -- North

def gridValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Prop :=
  match dir.val with
  | 0 => p.1.val < n
  | 1 => 0 < p.2.val
  | 2 => 0 < p.1.val
  | _ => p.2.val < m

def mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : GridDart n m :=
  match dir with
  | ⟨0, _⟩ => (false, .inl (⟨p.1.val, h⟩, p.2))
  | ⟨1, _⟩ => (true,  .inr (p.1, ⟨p.2.val - 1, by
      have hp := p.2.isLt; change 0 < p.2.val at h; omega⟩))
  | ⟨2, _⟩ => (true,  .inl (⟨p.1.val - 1, by
      have hp := p.1.isLt; change 0 < p.1.val at h; omega⟩, p.2))
  | ⟨3, _⟩ => (false, .inr (p.1, ⟨p.2.val, h⟩))

lemma gridSrc_mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridSrc (mkGridDart p dir h) = p := by
  fin_cases dir <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [mkGridDart, gridSrc, gridValidDir] at h ⊢ <;> omega

lemma gridDir_mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridDir (mkGridDart p dir h) = dir := by
  fin_cases dir <;> rfl

lemma gridValidDir_of_dart {n m : ℕ} (d : GridDart n m) :
    gridValidDir (gridSrc d) (gridDir d) := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
    simp [gridSrc, gridDir, gridValidDir, i.isLt, j.isLt]

lemma mkGridDart_eta {n m : ℕ} (d : GridDart n m) :
    mkGridDart (gridSrc d) (gridDir d) (gridValidDir_of_dart d) = d := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
    simp [gridSrc, gridDir, mkGridDart]

lemma gridDart_ext {n m : ℕ} {d₁ d₂ : GridDart n m}
    (h1 : gridSrc d₁ = gridSrc d₂) (h2 : gridDir d₁ = gridDir d₂) : d₁ = d₂ := by
  rw [← mkGridDart_eta d₁, ← mkGridDart_eta d₂]
  congr 1

-- Next valid CW direction at p.
def nextValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Fin 4 :=
  if gridValidDir p (dir + 1) then dir + 1
  else if gridValidDir p (dir + 2) then dir + 2
  else if gridValidDir p (dir + 3) then dir + 3
  else dir

def prevValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Fin 4 :=
  if gridValidDir p (dir + 3) then dir + 3
  else if gridValidDir p (dir + 2) then dir + 2
  else if gridValidDir p (dir + 1) then dir + 1
  else dir

lemma nextValidDir_valid {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridValidDir p (nextValidDir p dir) := by
  dsimp only [nextValidDir]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · exact h

lemma prevValidDir_valid {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridValidDir p (prevValidDir p dir) := by
  dsimp only [prevValidDir]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · exact h

lemma prev_nextValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : prevValidDir p (nextValidDir p dir) = dir := by
  fin_cases dir <;> simp only [nextValidDir, prevValidDir] <;>
    split_ifs <;> simp_all

lemma next_prevValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : nextValidDir p (prevValidDir p dir) = dir := by
  fin_cases dir <;> simp only [nextValidDir, prevValidDir] <;>
    split_ifs <;> simp_all

def gridσ (n m : ℕ) : Equiv.Perm (GridDart n m) where
  toFun d := mkGridDart (gridSrc d) (nextValidDir (gridSrc d) (gridDir d))
    (nextValidDir_valid _ _ (gridValidDir_of_dart d))
  invFun d := mkGridDart (gridSrc d) (prevValidDir (gridSrc d) (gridDir d))
    (prevValidDir_valid _ _ (gridValidDir_of_dart d))
  left_inv d := by
    apply gridDart_ext
    · rw [gridSrc_mkGridDart, gridSrc_mkGridDart]
    · rw [gridDir_mkGridDart, gridSrc_mkGridDart, gridDir_mkGridDart]
      exact prev_nextValidDir _ _ (gridValidDir_of_dart d)
  right_inv d := by
    apply gridDart_ext
    · rw [gridSrc_mkGridDart, gridSrc_mkGridDart]
    · rw [gridDir_mkGridDart, gridSrc_mkGridDart, gridDir_mkGridDart]
      exact next_prevValidDir _ _ (gridValidDir_of_dart d)

def gridα (n m : ℕ) : Equiv.Perm (GridDart n m) where
  toFun d := (!d.1, d.2)
  invFun d := (!d.1, d.2)
  left_inv d := by rcases d with ⟨b, e⟩; cases b <;> rfl
  right_inv d := by rcases d with ⟨b, e⟩; cases b <;> rfl

def gridMap (n m : ℕ) : DartMap (GridDart n m) where
  α := gridα n m
  σ := gridσ n m
  α_sq d := by rcases d with ⟨b, e⟩; cases b <;> rfl
  α_ne d h := by rcases d with ⟨b, e⟩; cases b <;> simp [gridα] at h

lemma gridSrc_σ (n m : ℕ) (d : GridDart n m) :
    gridSrc ((gridMap n m).σ d) = gridSrc d :=
  gridSrc_mkGridDart _ _ _

lemma gridMap_sameCycle_σ_iff (n m : ℕ) (d₁ d₂ : GridDart n m) :
    (gridMap n m).σ.SameCycle d₁ d₂ ↔ gridSrc d₁ = gridSrc d₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ d₁ d₂).mp h
    suffices ∀ (r : ℕ) (d : GridDart n m), gridSrc (((gridMap n m).σ ^ r) d) = gridSrc d by
      rw [← hk, this]
    intro r; induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, gridSrc_σ, ih]
  · intro hsrc
    have hstep : ∀ d : GridDart n m, gridDir ((gridMap n m).σ d) =
        nextValidDir (gridSrc d) (gridDir d) := fun d => gridDir_mkGridDart _ _ _
    have hdir_reach : ∀ (p : Fin (n + 1) × Fin (m + 1)) (a b : Fin 4),
        gridValidDir p a → gridValidDir p b →
        ∃ k : ℕ, k ≤ 4 ∧ (nextValidDir p)^[k] a = b := by
      intro p a b ha hb
      by_cases h0 : b = a
      · exact ⟨0, by omega, h0.symm⟩
      by_cases h1 : b = a + 1
      · subst h1
        exact ⟨1, by omega, by simp [nextValidDir, hb]⟩
      by_cases h2 : b = a + 2
      · subst h2
        by_cases hv1 : gridValidDir p (a + 1)
        · exact ⟨2, by omega, by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
            have s1 : nextValidDir p a = a + 1 := by simp [nextValidDir, hv1]
            have e1 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
            rw [s1]; simp [nextValidDir, e1, hb]⟩
        · exact ⟨1, by omega, by simp [nextValidDir, hv1, hb]⟩
      · have h3 : b = a + 3 := by fin_cases a <;> fin_cases b <;> simp_all
        subst h3
        have e1 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
        have e2 : a + 2 + 1 = a + 3 := by fin_cases a <;> decide
        have e3 : a + 1 + 2 = a + 3 := by fin_cases a <;> decide
        by_cases hv1 : gridValidDir p (a + 1)
        · have s1 : nextValidDir p a = a + 1 := by simp [nextValidDir, hv1]
          by_cases hv2 : gridValidDir p (a + 2)
          · exact ⟨3, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              rw [s1]
              have s2 : nextValidDir p (a + 1) = a + 2 := by simp [nextValidDir, e1, hv2]
              rw [s2]; simp [nextValidDir, e2, hb]⟩
          · exact ⟨2, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              rw [s1]; simp [nextValidDir, e1, hv2, e3, hb]⟩
        · by_cases hv2 : gridValidDir p (a + 2)
          · exact ⟨2, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              have s1 : nextValidDir p a = a + 2 := by simp [nextValidDir, hv1, hv2]
              rw [s1]; simp [nextValidDir, e2, hb]⟩
          · exact ⟨1, by omega, by simp [nextValidDir, hv1, hv2, hb]⟩
    obtain ⟨k, _, hk⟩ := hdir_reach (gridSrc d₁) (gridDir d₁) (gridDir d₂)
      (gridValidDir_of_dart d₁) (hsrc ▸ gridValidDir_of_dart d₂)
    have hpow_src : ∀ (r : ℕ), gridSrc (((gridMap n m).σ ^ r) d₁) = gridSrc d₁ := by
      intro r; induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, gridSrc_σ, ih]
    have hpow_dir : ∀ (r : ℕ), gridDir (((gridMap n m).σ ^ r) d₁) =
        (nextValidDir (gridSrc d₁))^[r] (gridDir d₁) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, Function.iterate_succ_apply', ← ih, hpow_src]
    refine (sameCycle_iff_exists_pow _ d₁ d₂).mpr ⟨k, ?_⟩
    apply gridDart_ext
    · rw [hpow_src, hsrc]
    · rw [hpow_dir, hk]

-- Vertex bijection between (gridMap n m).Vert and Fin (n + 1) × Fin (m + 1).
def gridVertEquiv {n m : ℕ} (hn : 1 ≤ n) :
    (gridMap n m).Vert ≃ Fin (n + 1) × Fin (m + 1) :=
  Equiv.ofBijective
    (fun u => Quotient.liftOn u gridSrc (fun _ _ h => (gridMap_sameCycle_σ_iff n m _ _).mp h))
    ⟨by
      intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr ((gridMap_sameCycle_σ_iff n m a b).mpr h),
     by
      intro p
      by_cases hx : p.1.val < n
      · exact ⟨(gridMap n m).src (mkGridDart p 0 hx), gridSrc_mkGridDart p 0 hx⟩
      · have hx0 : 0 < p.1.val := by omega
        exact ⟨(gridMap n m).src (mkGridDart p 2 hx0), gridSrc_mkGridDart p 2 hx0⟩⟩

lemma gridVertEquiv_src {n m : ℕ} (hn : 1 ≤ n) (d : GridDart n m) :
    gridVertEquiv hn ((gridMap n m).src d) = gridSrc d := rfl

lemma gridMap_graph_iso {n m : ℕ} (hn : 1 ≤ n)
    (u v : (gridMap n m).Vert) :
    (gridMap n m).graph.Adj u v ↔
      (GridGraph n m).Adj (gridVertEquiv hn u) (gridVertEquiv hn v) := by
  constructor
  · rintro ⟨_, d, rfl, rfl⟩
    rw [gridVertEquiv_src, DartMap.dst, gridVertEquiv_src]
    rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
      simp [gridSrc, gridMap, gridα, GridGraph]
  · intro hadj
    obtain ⟨p, rfl⟩ := (gridVertEquiv hn).symm.surjective u
    obtain ⟨q, rfl⟩ := (gridVertEquiv hn).symm.surjective v
    simp only [Equiv.apply_symm_apply] at hadj
    have hne : (gridVertEquiv hn).symm p ≠ (gridVertEquiv hn).symm q :=
      fun h => hadj.ne ((gridVertEquiv hn).symm.injective h)
    refine ⟨hne, ?_⟩
    rcases hadj with ⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩
    · have hi : p.1.val < n := by have := q.1.isLt; omega
      refine ⟨(false, .inl (⟨p.1.val, hi⟩, p.2)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]; rfl
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]
        change ((⟨p.1.val, hi⟩ : Fin n).succ, p.2) = q
        exact Prod.ext (Fin.ext h1) h2
    · have hi : q.1.val < n := by have := p.1.isLt; omega
      refine ⟨(true, .inl (⟨q.1.val, hi⟩, q.2)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]
        change ((⟨q.1.val, hi⟩ : Fin n).succ, q.2) = p
        exact Prod.ext (Fin.ext h1) h2.symm
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]; rfl
    · have hj : p.2.val < m := by have := q.2.isLt; omega
      refine ⟨(false, .inr (p.1, ⟨p.2.val, hj⟩)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]; rfl
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]
        change (p.1, (⟨p.2.val, hj⟩ : Fin m).succ) = q
        exact Prod.ext h1 (Fin.ext h2)
    · have hj : q.2.val < m := by have := p.2.isLt; omega
      refine ⟨(true, .inr (q.1, ⟨q.2.val, hj⟩)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]
        change (q.1, (⟨q.2.val, hj⟩ : Fin m).succ) = p
        exact Prod.ext h1.symm (Fin.ext h2)
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]; rfl

-- Explicit face assignment for gridMap: interior unit squares + outer face `none`.
def gridFace {n m : ℕ} : GridDart n m → Option (Fin n × Fin m)
  | (false, .inl (i, j)) => if hj : j.val < m then some (i, ⟨j.val, hj⟩) else none
  | (false, .inr (i, j)) => if hi : 0 < i.val then some (⟨i.val - 1, by omega⟩, j) else none
  | (true,  .inl (i, j)) => if hj : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩) else none
  | (true,  .inr (i, j)) => if hi : i.val < n then some (⟨i.val, hi⟩, j) else none

lemma gridDir_σ (n m : ℕ) (d : GridDart n m) :
    gridDir ((gridMap n m).σ d) = nextValidDir (gridSrc d) (gridDir d) :=
  gridDir_mkGridDart _ _ _

lemma gridMap_φ_east {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m + 1)) :
    (gridMap n m).φ (false, .inl (i, j)) =
      if hj : j.val < m then (false, .inr (i.succ, ⟨j.val, hj⟩))
      else if hi : i.val + 1 < n then (false, .inl (⟨i.val + 1, hi⟩, j))
      else (true, .inr (i.succ, ⟨m - 1, by omega⟩)) := by
  change (gridMap n m).σ (true, .inl (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hj : j.val < m
    · rw [dif_pos hj]; rfl
    · rw [dif_neg hj]; by_cases hi : i.val + 1 < n
      · rw [dif_pos hi]; exact Prod.ext (Fin.ext rfl) rfl
      · rw [dif_neg hi]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
  · rw [gridDir_σ]
    change nextValidDir (i.succ, j) 2 = _
    dsimp only [nextValidDir]
    by_cases hj : j.val < m
    · rw [dif_pos hj, if_pos (show gridValidDir (i.succ, j) (2 + 1) from hj)]; rfl
    · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i.succ, j) (2 + 1) from hj)]
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi, if_pos (show gridValidDir (i.succ, j) (2 + 2) from hi)]; rfl
      · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i.succ, j) (2 + 2) from hi),
          if_pos (show gridValidDir (i.succ, j) (2 + 3) by change 0 < j.val; omega)]; rfl

lemma gridMap_φ_north {n m : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin m) :
    (gridMap n m).φ (false, .inr (i, j)) =
      if hi : 0 < i.val then (true, .inl (⟨i.val - 1, by omega⟩, j.succ))
      else if hj : j.val + 1 < m then (false, .inr (i, ⟨j.val + 1, hj⟩))
      else (false, .inl (⟨0, hn⟩, j.succ)) := by
  change (gridMap n m).σ (true, .inr (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
    · rw [dif_neg hi]; by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext rfl)
      · rw [dif_neg hj]; exact Prod.ext (Fin.ext (by change i.val = 0; omega)) rfl
  · rw [gridDir_σ]
    change nextValidDir (i, j.succ) 1 = _
    dsimp only [nextValidDir]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi, if_pos (show gridValidDir (i, j.succ) (1 + 1) from hi)]; rfl
    · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i, j.succ) (1 + 1) from hi)]
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj, if_pos (show gridValidDir (i, j.succ) (1 + 2) from hj)]; rfl
      · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i, j.succ) (1 + 2) from hj),
          if_pos (show gridValidDir (i, j.succ) (1 + 3) by change i.val < n; omega)]; rfl

lemma gridMap_φ_west {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m + 1)) :
    (gridMap n m).φ (true, .inl (i, j)) =
      if hj : 0 < j.val then (true, .inr (i.castSucc, ⟨j.val - 1, by omega⟩))
      else if hi : 0 < i.val then (true, .inl (⟨i.val - 1, by omega⟩, j))
      else (false, .inr (i.castSucc, ⟨0, hm⟩)) := by
  change (gridMap n m).σ (false, .inl (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
    · rw [dif_neg hj]; by_cases hi : 0 < i.val
      · rw [dif_pos hi]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
      · rw [dif_neg hi]; exact Prod.ext rfl (Fin.ext (by change j.val = 0; omega))
  · rw [gridDir_σ]
    change nextValidDir (i.castSucc, j) 0 = _
    dsimp only [nextValidDir]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj, if_pos (show gridValidDir (i.castSucc, j) (0 + 1) from hj)]; rfl
    · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i.castSucc, j) (0 + 1) from hj)]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi, if_pos (show gridValidDir (i.castSucc, j) (0 + 2) from hi)]; rfl
      · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i.castSucc, j) (0 + 2) from hi),
          if_pos (show gridValidDir (i.castSucc, j) (0 + 3) by change j.val < m; omega)]; rfl

lemma gridMap_φ_south {n m : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin m) :
    (gridMap n m).φ (true, .inr (i, j)) =
      if hi : i.val < n then (false, .inl (⟨i.val, hi⟩, j.castSucc))
      else if hj : 0 < j.val then (true, .inr (i, ⟨j.val - 1, by omega⟩))
      else (true, .inl (⟨n - 1, by omega⟩, j.castSucc)) := by
  change (gridMap n m).σ (false, .inr (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hi : i.val < n
    · rw [dif_pos hi]; rfl
    · rw [dif_neg hi]; by_cases hj : 0 < j.val
      · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
      · rw [dif_neg hj]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
  · rw [gridDir_σ]
    change nextValidDir (i, j.castSucc) 3 = _
    dsimp only [nextValidDir]
    by_cases hi : i.val < n
    · rw [dif_pos hi, if_pos (show gridValidDir (i, j.castSucc) (3 + 1) from hi)]; rfl
    · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i, j.castSucc) (3 + 1) from hi)]
      by_cases hj : 0 < j.val
      · rw [dif_pos hj, if_pos (show gridValidDir (i, j.castSucc) (3 + 2) from hj)]; rfl
      · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i, j.castSucc) (3 + 2) from hj),
          if_pos (show gridValidDir (i, j.castSucc) (3 + 3) by change 0 < i.val; omega)]; rfl

lemma gridFace_φ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (d : GridDart n m) :
    gridFace ((gridMap n m).φ d) = gridFace d := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b
  · rw [gridMap_φ_east hm]
    by_cases hj : j.val < m
    · rw [dif_pos hj]; simp [gridFace, hj]
    · rw [dif_neg hj]
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi]; simp [gridFace, hj]
      · rw [dif_neg hi]; simp [gridFace, hj]; omega
  · rw [gridMap_φ_west hm]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]; simp [gridFace, hj]
    · rw [dif_neg hj]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi]; simp [gridFace, hj]
      · rw [dif_neg hi]; simp [gridFace, hj]; omega
  · rw [gridMap_φ_north hn]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]; simp [gridFace, hi]
    · rw [dif_neg hi]
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]; simp [gridFace, hi]
      · rw [dif_neg hj]; simp [gridFace, hi]; omega
  · rw [gridMap_φ_south hn]
    by_cases hi : i.val < n
    · rw [dif_pos hi]; simp [gridFace, hi]
    · rw [dif_neg hi]
      by_cases hj : 0 < j.val
      · rw [dif_pos hj]; simp [gridFace, hi]
      · rw [dif_neg hj]; simp [gridFace, hi]; omega

lemma gridMap_sameCycle_φ_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (d₁ d₂ : GridDart n m) :
    (gridMap n m).φ.SameCycle d₁ d₂ ↔ gridFace d₁ = gridFace d₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ d₁ d₂).mp h
    suffices ∀ (r : ℕ) (d : GridDart n m), gridFace (((gridMap n m).φ ^ r) d) = gridFace d by
      rw [← hk, this]
    intro r; induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, gridFace_φ hn hm, ih]
  · intro hface
    have hstep : ∀ d : GridDart n m, (gridMap n m).φ.SameCycle d ((gridMap n m).φ d) :=
      fun d => ⟨1, by simp⟩
    have hint : ∀ (a : Fin n) (b : Fin m) (d : GridDart n m),
        gridFace d = some (a, b) →
        (gridMap n m).φ.SameCycle d (false, .inl (a, b.castSucc)) := by
      intro a b d hd
      rcases d with ⟨bo, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases bo <;> dsimp [gridFace] at hd
      · by_cases hj : j.val < m
        · rw [dif_pos hj] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have heq : ((false, .inl (i, j)) : GridDart n m) = (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq]
        · rw [dif_neg hj] at hd; cases hd
      · by_cases hj : 0 < j.val
        · rw [dif_pos hj] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (true, .inl (i, j))
          rw [gridMap_φ_west hm, dif_pos hj] at h1
          have h2 := hstep (true, .inr (i.castSucc, ⟨j.val - 1, by omega⟩))
          rw [gridMap_φ_south hn, dif_pos (show i.castSucc.val < n from i.isLt)] at h2
          have heq : ((false, .inl (⟨i.castSucc.val, i.isLt⟩, (⟨j.val - 1, by omega⟩ : Fin m).castSucc)) :
              GridDart n m) = (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq] at h2
          exact h1.trans h2
        · rw [dif_neg hj] at hd; cases hd
      · by_cases hi : 0 < i.val
        · rw [dif_pos hi] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (false, .inr (i, j))
          rw [gridMap_φ_north hn, dif_pos hi] at h1
          have h2 := hstep (true, .inl (⟨i.val - 1, by omega⟩, j.succ))
          rw [gridMap_φ_west hm, dif_pos (show 0 < j.succ.val from Nat.succ_pos j.val)] at h2
          have h3 := hstep (true, .inr ((⟨i.val - 1, by omega⟩ : Fin n).castSucc, ⟨j.succ.val - 1, by omega⟩))
          rw [gridMap_φ_south hn, dif_pos (by simp; omega)] at h3
          have heq : ((false, .inl (⟨(⟨i.val - 1, by omega⟩ : Fin n).castSucc.val, by simp; omega⟩,
              (⟨j.succ.val - 1, by omega⟩ : Fin m).castSucc)) : GridDart n m) =
              (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext (by simpa using hd.1)) (Fin.ext (by simpa using hd.2))
          rw [heq] at h3
          exact h1.trans (h2.trans h3)
        · rw [dif_neg hi] at hd; cases hd
      · by_cases hi : i.val < n
        · rw [dif_pos hi] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (true, .inr (i, j))
          rw [gridMap_φ_south hn, dif_pos hi] at h1
          have heq : ((false, .inl (⟨i.val, hi⟩, j.castSucc)) : GridDart n m) =
              (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq] at h1
          exact h1
        · rw [dif_neg hi] at hd; cases hd
    let root : GridDart n m := (true, .inl (⟨0, hn⟩, 0))
    have hbot : ∀ (k : ℕ) (hk : k < n),
        (gridMap n m).φ.SameCycle (true, .inl (⟨k, hk⟩, 0)) root := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 := hstep (true, .inl (⟨k + 1, hk⟩, (0 : Fin (m + 1))))
        rw [gridMap_φ_west hm, dif_neg (by simp), dif_pos (Nat.succ_pos k)] at h1
        exact h1.trans (ih (by omega))
    have hright : ∀ (k : ℕ) (hk : k < m),
        (gridMap n m).φ.SameCycle (true, .inr (Fin.last n, ⟨k, hk⟩)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (true, .inr (Fin.last n, ⟨0, hk⟩))
        rw [gridMap_φ_south hn, dif_neg (by simp), dif_neg (by simp)] at h1
        exact h1.trans (hbot (n - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (true, .inr (Fin.last n, ⟨k + 1, hk⟩))
        rw [gridMap_φ_south hn, dif_neg (by simp), dif_pos (Nat.succ_pos k)] at h1
        exact h1.trans (ih (by omega))
    have htop : ∀ (k : ℕ) (hk : k < n),
        (gridMap n m).φ.SameCycle (false, .inl (⟨n - 1 - k, by omega⟩, Fin.last m)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (false, .inl (⟨n - 1 - 0, by omega⟩, Fin.last m))
        rw [gridMap_φ_east hm, dif_neg (by simp), dif_neg (by simp; omega)] at h1
        have heq : ((⟨n - 1 - 0, by omega⟩ : Fin n).succ) = Fin.last n := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (hright (m - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (false, .inl (⟨n - 1 - (k + 1), by omega⟩, Fin.last m))
        rw [gridMap_φ_east hm, dif_neg (by simp), dif_pos (by simp; omega)] at h1
        have heq : (⟨n - 1 - (k + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (ih (by omega))
    have hleft : ∀ (k : ℕ) (hk : k < m),
        (gridMap n m).φ.SameCycle (false, .inr (0, ⟨m - 1 - k, by omega⟩)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (false, .inr (0, ⟨m - 1 - 0, by omega⟩))
        rw [gridMap_φ_north hn, dif_neg (by simp), dif_neg (by simp; omega)] at h1
        have heq1 : (⟨0, hn⟩ : Fin n) = ⟨n - 1 - (n - 1), by omega⟩ := by apply Fin.ext; simp
        have heq2 : ((⟨m - 1 - 0, by omega⟩ : Fin m).succ) = Fin.last m := by
          apply Fin.ext; simp; omega
        rw [heq1, heq2] at h1
        exact h1.trans (htop (n - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (false, .inr (0, ⟨m - 1 - (k + 1), by omega⟩))
        rw [gridMap_φ_north hn, dif_neg (by simp), dif_pos (by simp; omega)] at h1
        have heq : (⟨m - 1 - (k + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - k, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (ih (by omega))
    have hout : ∀ d : GridDart n m, gridFace d = none → (gridMap n m).φ.SameCycle d root := by
      intro d hd
      rcases d with ⟨bo, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases bo <;> dsimp [gridFace] at hd
      · by_cases hj : j.val < m
        · rw [dif_pos hj] at hd; cases hd
        · have hj' : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
          subst hj'
          have hi' : i = ⟨n - 1 - (n - 1 - i.val), by omega⟩ :=
            Fin.ext (by have := i.isLt; simp; omega)
          rw [hi']; exact htop (n - 1 - i.val) (by omega)
      · by_cases hj : 0 < j.val
        · rw [dif_pos hj] at hd; cases hd
        · have hj' : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
          subst hj'
          exact hbot i.val i.isLt
      · by_cases hi : 0 < i.val
        · rw [dif_pos hi] at hd; cases hd
        · have hi' : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
          subst hi'
          have hj' : j = ⟨m - 1 - (m - 1 - j.val), by omega⟩ :=
            Fin.ext (by have := j.isLt; simp; omega)
          rw [hj']; exact hleft (m - 1 - j.val) (by omega)
      · by_cases hi : i.val < n
        · rw [dif_pos hi] at hd; cases hd
        · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
          subst hi'
          exact hright j.val j.isLt
    cases hf : gridFace d₁ with
    | none =>
      exact (hout d₁ hf).trans (hout d₂ (hface.symm.trans hf)).symm
    | some p =>
      exact (hint p.1 p.2 d₁ hf).trans (hint p.1 p.2 d₂ (hface.symm.trans hf)).symm

def gridFaceEquiv {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (gridMap n m).Face ≃ Option (Fin n × Fin m) :=
  Equiv.ofBijective
    (fun f => Quotient.liftOn f gridFace (fun _ _ h => (gridMap_sameCycle_φ_iff hn hm _ _).mp h))
    ⟨by
      intro f1 f2 h
      induction f1 using Quotient.ind with
      | _ a =>
        induction f2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr ((gridMap_sameCycle_φ_iff hn hm a b).mpr h),
     by
      intro o
      cases o with
      | none =>
        refine ⟨(gridMap n m).face (true, .inl (⟨0, hn⟩, 0)), ?_⟩
        change gridFace (true, .inl (⟨0, hn⟩, 0)) = none
        simp [gridFace]
      | some p =>
        refine ⟨(gridMap n m).face (false, .inl (p.1, p.2.castSucc)), ?_⟩
        change gridFace (false, .inl (p.1, p.2.castSucc)) = some p
        simp [gridFace, p.2.isLt]⟩

theorem gridMap_isGenusZero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (gridMap n m).IsGenusZero := by
  have hconn : (gridMap n m).IsConnected := by
    refine ⟨⟨(false, .inl (⟨0, hn⟩, 0))⟩, ?_⟩
    let iso : (gridMap n m).graph ≃g GridGraph n m :=
      ⟨gridVertEquiv hn, fun {a b} => (gridMap_graph_iso hn a b).symm⟩
    exact iso.connected_iff.mpr (gridGraph_connected n m)
  refine ⟨hconn, ?_⟩
  have hV : (gridMap n m).V = (n + 1) * (m + 1) := by
    rw [DartMap.V, numCycles_eq_card, Fintype.card_congr (gridVertEquiv hn)]
    simp
  have hF : (gridMap n m).F = n * m + 1 := by
    rw [DartMap.F, numCycles_eq_card, Fintype.card_congr (gridFaceEquiv hn hm)]
    simp
  have hE : (gridMap n m).E = n * (m + 1) + (n + 1) * m := by
    have h2 := (gridMap n m).two_mul_E
    have hcard : Fintype.card (GridDart n m) = 2 * (n * (m + 1) + (n + 1) * m) := by
      simp [GridDart, GridEdge]
    omega
  rw [hV, hF, hE]
  ring

end
end GridDartMap

-- ============================================================================
-- Section 3C: Face Lengths and Exact Properties of addLeaf and addChord
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} [Fintype D] (M : DartMap D)

def faceLen (f : M.Face) : ℕ :=
  (Finset.univ.filter fun d : D => M.face d = f).card

lemma faceLen_pos (f : M.Face) : 0 < M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

lemma faceLen_eq_min_period (d : D) :
    (M.φ ^ M.faceLen (M.face d)) d = d ∧
    ∀ k, 0 < k → k < M.faceLen (M.face d) → (M.φ ^ k) d ≠ d := by
  obtain ⟨m, hm0, hmd, hmin⟩ := exists_minimal_pos_pow M.φ (Equiv.Perm.SameCycle.refl M.φ d)
  let s : Finset D := Finset.univ.filter fun x : D => M.face x = M.face d
  let g : Fin m → s := fun j => ⟨(M.φ ^ j.val) d, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, toOrbit_pow M.φ j.val d⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hval : (M.φ ^ a.val) d = (M.φ ^ b.val) d := congrArg Subtype.val hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hdiff : (M.φ ^ (b.val - a.val)) d = d := by
          apply (M.φ ^ a.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
          exact hval.symm
        exact (hmin (b.val - a.val) (by omega) (by omega)).1 hdiff
      · have hdiff : (M.φ ^ (a.val - b.val)) d = d := by
          apply (M.φ ^ b.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega]
          exact hval
        exact (hmin (a.val - b.val) (by omega) (by omega)).1 hdiff
    · rintro ⟨x, hx⟩
      have hsame : M.φ.SameCycle d x := ((toOrbit_eq_iff M.φ x d).mp (Finset.mem_filter.mp hx).2).symm
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.φ hsame
      have hmul : ∀ q : ℕ, (M.φ ^ (m * q)) d = d := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmd, ih]
      have hmod : (M.φ ^ (k % m)) d = x := by
        rw [← hk]
        conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      exact ⟨⟨k % m, Nat.mod_lt k hm0⟩, Subtype.ext hmod⟩
  have hcard : m = M.faceLen (M.face d) := by
    have := Fintype.card_of_bijective hg
    rw [Fintype.card_coe] at this
    simpa [s, faceLen] using this
  rw [← hcard]
  exact ⟨hmd, fun k hk0 hkm => (hmin k hk0 hkm).1⟩

lemma faceLen_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < M.faceLen (M.face d)) (hj : j < M.faceLen (M.face d)) :
    (M.φ ^ i) d = (M.φ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    have hmin := (M.faceLen_eq_min_period d).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (M.φ ^ (j - i)) d = d := by
        apply (M.φ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact hmin (j - i) (by omega) (by omega) hdiff
    · have hdiff : (M.φ ^ (i - j)) d = d := by
        apply (M.φ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact hmin (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma src_φ (d : D) : M.src (M.φ d) = M.dst d := by
  change M.src (M.σ (M.α d)) = M.src (M.α d)
  exact M.src_σ (M.α d)

lemma faceLen_ge_three (hconn : M.IsConnected) (hsimp : M.IsSimple) (hV3 : 3 ≤ M.V)
    (f : M.Face) : 3 ≤ M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    change 3 ≤ M.faceLen (M.face d)
    have hpos := M.faceLen_pos (M.face d)
    obtain ⟨hper, hmin⟩ := M.faceLen_eq_min_period d
    by_contra hlt
    have h12 : M.faceLen (M.face d) = 1 ∨ M.faceLen (M.face d) = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, pow_one] at hper
      have : M.src d = M.dst d := by rw [← M.src_φ d, hper]
      exact hsimp.1 d this
    · rw [h2, pow_two, Equiv.Perm.mul_apply] at hper
      let d' := M.φ d
      have hs1 : M.src d' = M.dst d := M.src_φ d
      have hs2 : M.dst d' = M.src d := by
        rw [← M.src_φ d']; exact congrArg M.src hper
      have hd'_eq : d' = M.α d :=
        hsimp.2 d' (M.α d) hs1 (by simpa [dst, M.α_sq] using hs2)
      have hσα : M.σ (M.α d) = M.α d := hd'_eq
      have hσd : M.σ d = d := by
        have : M.φ (M.α d) = d := hd'_eq ▸ hper
        simpa [φ, M.α_sq] using this
      -- Now {M.src d, M.dst d} is closed under M.graph.Adj, contradicting hconn + 3 <= M.V!
      have hclosed : ∀ {a b : M.Vert}, M.graph.Walk a b →
          (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons u z _ hadj _ ih =>
          intro hu; apply ih
          rcases hadj with ⟨_, e, heu, hez⟩
          rcases hu with rfl | rfl
          · have hed : e = d := fix_orbit_unique M.σ hσd ((toOrbit_eq_iff M.σ d e).mp heu.symm)
            subst hed; exact Or.inr hez.symm
          · have hed : e = M.α d := fix_orbit_unique M.σ hσα ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
            subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
      have hall : ∀ v : M.Vert, v = M.src d ∨ v = M.dst d := by
        intro v; obtain ⟨w⟩ := hconn.2 (M.src d) v; exact hclosed w (Or.inl rfl)
      have hV2 : M.V ≤ 2 := by
        rw [V, numCycles_eq_card]
        have hsub : (Finset.univ : Finset M.Vert) ⊆ ({M.src d, M.dst d} : Finset M.Vert) := by
          intro v _; simp [hall v]
        have hle := Finset.card_le_card hsub
        have hle2 : ({M.src d, M.dst d} : Finset M.Vert).card ≤ 2 := Finset.card_le_two
        simpa [Vert] using hle.trans hle2
      omega

lemma isTriangulation_of_faceLen_le_three (hg0 : M.IsGenusZero) (hsimp : M.IsSimple)
    (hV3 : 3 ≤ M.V) (hle : ∀ f : M.Face, M.faceLen f ≤ 3) : M.IsTriangulation := by
  refine ⟨hg0, hsimp, fun d => ?_⟩
  have hge := M.faceLen_ge_three hg0.1 hsimp hV3 (M.face d)
  have hle' := hle (M.face d)
  have heq : M.faceLen (M.face d) = 3 := by omega
  simpa [heq] using (M.faceLen_eq_min_period d).1

-- Helper: SameCycle characterization of insertBefore π t and extendFix π.
lemma insertBefore_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (t a b : A) :
    (insertBefore π t).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have h1 := skipElem_sameCycle_iff (insertBefore π t) none
    ⟨some a, Option.some_ne_none a⟩ ⟨some b, Option.some_ne_none b⟩
  rw [← h1]
  let e : {o : Option A // o ≠ none} ≃ A :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun _ => rfl }
  have hconj : ∀ u : {o : Option A // o ≠ none},
      e (skipElem (insertBefore π t) none u) = π (e u) := by
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some x => by_cases h : π x = t <;> simp [e, skipElem, insertBefore, h]
  have hpow : ∀ (n : ℕ) (u : {o : Option A // o ≠ none}),
      e (((skipElem (insertBefore π t) none) ^ n) u) = (π ^ n) (e u) := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa [e] using (hpow k ⟨some a, Option.some_ne_none a⟩).symm.trans (congrArg e hk)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [hpow]; exact hk

lemma insertBefore_sameCycle_none {A : Type} (π : Equiv.Perm A) (t : A) :
    (insertBefore π t).SameCycle none (some t) :=
  ⟨1, by simp [insertBefore]⟩

lemma extendFix_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (a b : A) :
    (extendFix π).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have hpow : ∀ (n : ℕ) (x : A), ((extendFix π) ^ n) (some x) = some ((π ^ n) x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      rfl
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; rw [hpow] at hk; exact ⟨k, Option.some.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow, hk]⟩

lemma extendFix_not_sameCycle_none_some {A : Type} [Fintype A] (π : Equiv.Perm A) (a : A) :
    ¬ (extendFix π).SameCycle none (some a) := by
  intro h
  have := fix_orbit_unique (extendFix π) rfl h
  cases this

-- Exact φ formula for addLeaf.
omit [Fintype D] in
lemma addLeaf_φ (d : D) :
    (M.addLeaf d).φ = insertBefore (insertBefore M.φ d) (some d) := by
  apply Equiv.ext; intro o
  rcases o with _ | (_ | x)
  · simp [φ, addLeaf, insertBefore, extendFix]
  · simp [φ, addLeaf, insertBefore, extendFix]
  · change (extendFix (insertBefore M.σ d)) (some (some (M.α x))) = _
    dsimp only [extendFix, insertBefore]
    by_cases h : M.σ (M.α x) = d
    · have hφ : M.φ x = d := h
      simp [h, hφ]
    · have hφ : M.φ x ≠ d := h
      simp [h, hφ]; rfl

lemma addLeaf_E (d : D) : (M.addLeaf d).E = M.E + 1 := by
  have h1 := M.two_mul_E
  have h2 := (M.addLeaf d).two_mul_E
  have hcard : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
  omega

lemma addLeaf_V (d : D) : (M.addLeaf d).V = M.V + 1 := by
  change numCycles (extendFix (insertBefore M.σ d)) = numCycles M.σ + 1
  rw [numCycles_extendFix, numCycles_insertBefore]

lemma addLeaf_F (d : D) : (M.addLeaf d).F = M.F := by
  change numCycles (M.addLeaf d).φ = numCycles M.φ
  rw [M.addLeaf_φ d, numCycles_insertBefore, numCycles_insertBefore]

lemma addLeaf_properties (d : D) (hg0 : M.IsGenusZero) (hsimp : M.IsSimple) :
    (M.addLeaf d).IsGenusZero ∧
    (M.addLeaf d).IsSimple ∧
    ∃ (ιV : M.Vert ↪ (M.addLeaf d).Vert) (ιF : M.Face ≃ (M.addLeaf d).Face),
      (∀ x : D, ιV (M.src x) = (M.addLeaf d).src (some (some x))) ∧
      (∀ u : M.Vert, ιV u ≠ (M.addLeaf d).src none) ∧
      (∀ u v : M.Vert, M.graph.Adj u v → (M.addLeaf d).graph.Adj (ιV u) (ιV v)) ∧
      (∀ u : M.Vert, (M.addLeaf d).graph.Adj ((M.addLeaf d).src none) (ιV u) ↔ u = M.src d) ∧
      (∀ x : D, ιF (M.face x) = (M.addLeaf d).face (some (some x))) ∧
      ((M.addLeaf d).face none = ιF (M.face d)) ∧
      ((M.addLeaf d).φ none = some (some d)) ∧
      (∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f) ∧
      ((M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2) := by
  have hσ_some : ∀ a b : D, (M.addLeaf d).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
    intro a b
    change (extendFix (insertBefore M.σ d)).SameCycle (some (some a)) (some (some b)) ↔ _
    rw [extendFix_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hσ_sn : (M.addLeaf d).src (some none) = (M.addLeaf d).src (some (some d)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    change (extendFix (insertBefore M.σ d)).SameCycle (some none) (some (some d))
    rw [extendFix_sameCycle_some_iff]
    exact insertBefore_sameCycle_none M.σ d
  have hσ_n_ne : ∀ o : Option D, (M.addLeaf d).src none ≠ (M.addLeaf d).src (some o) := by
    intro o h
    have hsc := (toOrbit_eq_iff _ _ _).mp h
    exact extendFix_not_sameCycle_none_some (insertBefore M.σ d) o hsc
  let ιV : M.Vert ↪ (M.addLeaf d).Vert :=
    { toFun := fun u => Quotient.liftOn u (fun x => (M.addLeaf d).src (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hσ_some a b).mpr hab))
      inj' := fun u v h => by
        induction u using Quotient.ind with
        | _ a =>
          induction v using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.σ a b).mpr ((hσ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)) }
  have hιV_src : ∀ x : D, ιV (M.src x) = (M.addLeaf d).src (some (some x)) := fun _ => rfl
  have hιV_ne_w : ∀ u : M.Vert, ιV u ≠ (M.addLeaf d).src none := by
    intro u; induction u using Quotient.ind with | _ x => exact (hσ_n_ne (some x)).symm
  have hιV_adj : ∀ u v : M.Vert, M.graph.Adj u v → (M.addLeaf d).graph.Adj (ιV u) (ιV v) := by
    rintro u v ⟨hne, x, rfl, rfl⟩
    exact ⟨fun h => hne (ιV.injective h), some (some x), rfl, rfl⟩
  have hw_adj : ∀ u : M.Vert, (M.addLeaf d).graph.Adj ((M.addLeaf d).src none) (ιV u) ↔ u = M.src d := by
    intro u
    constructor
    · rintro ⟨_, x, hx1, hx2⟩
      have hxn : x = none := fix_orbit_unique (M.addLeaf d).σ rfl ((toOrbit_eq_iff _ none x).mp hx1.symm)
      subst hxn
      have hdst : (M.addLeaf d).dst none = ιV (M.src d) := by
        change (M.addLeaf d).src (some none) = (M.addLeaf d).src (some (some d))
        exact hσ_sn
      exact (ιV.injective (hdst.symm.trans hx2)).symm
    · rintro rfl
      exact ⟨(hιV_ne_w (M.src d)).symm, none, rfl, hσ_sn⟩
  have hconn' : (M.addLeaf d).IsConnected := by
    have : Nonempty (M.addLeaf d).Vert := ⟨(M.addLeaf d).src none⟩
    refine ⟨⟨none⟩, ⟨?_⟩⟩
    have hcover : ∀ v : (M.addLeaf d).Vert, v = (M.addLeaf d).src none ∨ ∃ u : M.Vert, v = ιV u := by
      intro v; induction v using Quotient.ind with
      | _ o =>
        rcases o with _ | (_ | x)
        · exact Or.inl rfl
        · exact Or.inr ⟨M.src d, hσ_sn⟩
        · exact Or.inr ⟨M.src x, rfl⟩
    have hreach_base : ∀ v : (M.addLeaf d).Vert,
        (M.addLeaf d).graph.Reachable ((M.addLeaf d).src none) v := by
      intro v
      rcases hcover v with rfl | ⟨u, rfl⟩
      · exact .rfl
      · have h1 : (M.addLeaf d).graph.Reachable ((M.addLeaf d).src none) (ιV (M.src d)) :=
          ((hw_adj (M.src d)).mpr rfl).reachable
        let f : M.graph →g (M.addLeaf d).graph := ⟨ιV, fun h => hιV_adj _ _ h⟩
        exact h1.trans ((hg0.1.2 (M.src d) u).map f)
    intro a b
    exact (hreach_base a).symm.trans (hreach_base b)
  have hg0' : (M.addLeaf d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have hV := M.addLeaf_V d
    have hF := M.addLeaf_F d
    have hE := M.addLeaf_E d
    have := hg0.2
    omega
  have hsimp' : (M.addLeaf d).IsSimple := by
    constructor
    · intro o
      rcases o with _ | (_ | x)
      · exact hσ_n_ne none
      · exact (hσ_n_ne none).symm
      · intro h; exact hsimp.1 x (ιV.injective h)
    · intro a b hs ht
      rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
      · rfl
      · exact (hσ_n_ne none hs).elim
      · exact (hσ_n_ne (some y) hs).elim
      · exact ((hσ_n_ne none).symm hs).elim
      · rfl
      · exact (hσ_n_ne (some (M.α y)) ht).elim
      · exact ((hσ_n_ne (some x)).symm hs).elim
      · exact ((hσ_n_ne (some (M.α x))).symm ht).elim
      · have hx : M.src x = M.src y := ιV.injective hs
        have hy : M.dst x = M.dst y := ιV.injective ht
        exact congrArg (some ∘ some) (hsimp.2 x y hx hy)
  -- Face bijection ιF
  have hφ_some : ∀ a b : D, (M.addLeaf d).φ.SameCycle (some (some a)) (some (some b)) ↔ M.φ.SameCycle a b := by
    intro a b
    rw [M.addLeaf_φ d, insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hφ_n : (M.addLeaf d).face none = (M.addLeaf d).face (some (some d)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    rw [M.addLeaf_φ d]
    exact insertBefore_sameCycle_none _ (some d)
  have hφ_sn : (M.addLeaf d).face (some none) = (M.addLeaf d).face (some (some d)) := by
    have h1 : (M.addLeaf d).φ (some none) = none := by simp [M.addLeaf_φ d, insertBefore]
    rw [← hφ_n, ← h1]; exact ((M.addLeaf d).face_φ (some none)).symm
  let ιF : M.Face ≃ (M.addLeaf d).Face :=
    Equiv.ofBijective
      (fun f => Quotient.liftOn f (fun x => (M.addLeaf d).face (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hφ_some a b).mpr hab)))
      ⟨fun f1 f2 h => by
        induction f1 using Quotient.ind with
        | _ a =>
          induction f2 using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.φ a b).mpr ((hφ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)),
       fun f => by
        induction f using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact ⟨M.face d, hφ_n.symm⟩
          · exact ⟨M.face d, hφ_sn.symm⟩
          · exact ⟨M.face x, rfl⟩⟩
  have hιF_face : ∀ x : D, ιF (M.face x) = (M.addLeaf d).face (some (some x)) := fun _ => rfl
  have hlen_ne : ∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f := by
    intro f hf
    let s1 := Finset.univ.filter fun x : D => M.face x = f
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addLeaf d).face o = ιF f
    have hbij : s2 = s1.image (fun x => some (some x)) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases o with _ | (_ | x)
      · constructor
        · intro h; exact (hf (ιF.injective (h.symm.trans hφ_n))).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact (hf (ιF.injective (h.symm.trans hφ_sn))).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact ⟨x, ιF.injective h, rfl⟩
        · rintro ⟨y, hy, h⟩; cases h; exact congrArg ιF hy
    dsimp only [faceLen]
    change s2.card = s1.card
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
  have hlen_eq : (M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2 := by
    let s1 := Finset.univ.filter fun x : D => M.face x = M.face d
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addLeaf d).face o = ιF (M.face d)
    have hbij : s2 = insert none (insert (some none) (s1.image (fun x => some (some x)))) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      rcases o with _ | (_ | x)
      · simp [hφ_n, hιF_face]
      · simp [hφ_sn, hιF_face]
      · constructor
        · intro h; right; right; exact ⟨x, ιF.injective h, rfl⟩
        · rintro (h | h | ⟨y, hy, h⟩)
          · cases h
          · cases h
          · cases h; exact congrArg ιF hy
    dsimp only [faceLen]
    change s2.card = s1.card + 2
    rw [hbij, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
    · simp
    · simp
  refine ⟨hg0', hsimp', ιV, ιF, hιV_src, hιV_ne_w, hιV_adj, hw_adj, hιF_face, hφ_n,
    by simp [M.addLeaf_φ d, insertBefore], hlen_ne, hlen_eq⟩

lemma addLeaf_φ_pow (d : D) (j : ℕ) (hj : j < M.faceLen (M.face d)) :
    ((M.addLeaf d).φ ^ (j + 1)) none = some (some ((M.φ ^ j) d)) := by
  induction j with
  | zero => simp [M.addLeaf_φ d, insertBefore]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), M.addLeaf_φ d]
    have hmin := (M.faceLen_eq_min_period d).2
    have hne : M.φ ((M.φ ^ j) d) ≠ d := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact hmin (j + 1) (by omega) hj
    simp [insertBefore, hne, pow_succ', Equiv.Perm.mul_apply]

-- Exact φ formula for addChord (when d₁ ≠ d₂).
omit [Fintype D] in
lemma addChord_φ (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    (M.addChord d₁ d₂).φ =
      insertBefore (insertBefore M.φ d₁) (some d₂) * Equiv.swap none (some none) := by
  apply Equiv.ext; intro o
  rcases o with _ | (_ | x)
  · simp [φ, addChord, insertBefore, hne]
  · simp [φ, addChord, insertBefore]
  · change (insertBefore (insertBefore M.σ d₁) (some d₂)) (some (some (M.α x))) =
      (insertBefore (insertBefore M.φ d₁) (some d₂)) (some (some x))
    dsimp only [insertBefore]
    by_cases h1 : M.σ (M.α x) = d₁
    · have hφ : M.φ x = d₁ := h1
      simp [h1, hφ]
    · have hφ : M.φ x ≠ d₁ := h1
      by_cases h2 : M.σ (M.α x) = d₂
      · have hφ2 : M.φ x = d₂ := h2
        simp [h2, hφ2]
      · have hφ2 : M.φ x ≠ d₂ := h2
        simp [h1, hφ, h2, hφ2]; rfl

lemma addChord_E (d₁ d₂ : D) : (M.addChord d₁ d₂).E = M.E + 1 := by
  have h1 := M.two_mul_E
  have h2 := (M.addChord d₁ d₂).two_mul_E
  have hcard : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
  omega

lemma addChord_V (d₁ d₂ : D) : (M.addChord d₁ d₂).V = M.V := by
  change numCycles (insertBefore (insertBefore M.σ d₁) (some d₂)) = numCycles M.σ
  rw [numCycles_insertBefore, numCycles_insertBefore]

lemma addChord_F (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.face d₁ = M.face d₂) :
    (M.addChord d₁ d₂).F = M.F + 1 := by
  change numCycles (M.addChord d₁ d₂).φ = numCycles M.φ + 1
  rw [M.addChord_φ d₁ d₂ hne]
  let π := insertBefore (insertBefore M.φ d₁) (some d₂)
  have hsame : π.SameCycle none (some none) := by
    have h1 : π.SameCycle none (some (some d₂)) := insertBefore_sameCycle_none _ (some d₂)
    have h2 : π.SameCycle (some none) (some (some d₁)) := by
      rw [insertBefore_sameCycle_some_iff]
      exact insertBefore_sameCycle_none M.φ d₁
    have h12 : π.SameCycle (some (some d₂)) (some (some d₁)) := by
      rw [insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
      exact ((toOrbit_eq_iff M.φ d₁ d₂).mp hface).symm
    exact (h1.trans h12).trans h2.symm
  have hinc := numCycles_mul_swap_of_sameCycle π (by simp) hsame
  have hπ : numCycles π = numCycles M.φ := by
    dsimp [π]; rw [numCycles_insertBefore, numCycles_insertBefore]
  rw [← hπ]
  convert hinc.symm

-- Exact face-splitting properties of addChord!
lemma addChord_properties (d₁ d₂ : D) (hg0 : M.IsGenusZero) (hsimp : M.IsSimple)
    (hface : M.face d₁ = M.face d₂) (hne : d₁ ≠ d₂)
    (hsrc_ne : M.src d₁ ≠ M.src d₂) (hnadj : ¬ M.graph.Adj (M.src d₁) (M.src d₂))
    {k₁ : ℕ} (hk1_pos : 0 < k₁) (hk1_lt : k₁ < M.faceLen (M.face d₁))
    (hk1_eq : (M.φ ^ k₁) d₁ = d₂) :
    (M.addChord d₁ d₂).IsGenusZero ∧
    (M.addChord d₁ d₂).IsSimple ∧
    ∃ (ιV : M.Vert ≃ (M.addChord d₁ d₂).Vert),
      (∀ x : D, ιV (M.src x) = (M.addChord d₁ d₂).src (some (some x))) ∧
      (ιV (M.src d₁) = (M.addChord d₁ d₂).src (some none)) ∧
      (ιV (M.src d₂) = (M.addChord d₁ d₂).src none) ∧
      (∀ u v : M.Vert, (M.addChord d₁ d₂).graph.Adj (ιV u) (ιV v) ↔
        M.graph.Adj u v ∨ (u = M.src d₁ ∧ v = M.src d₂) ∨ (u = M.src d₂ ∧ v = M.src d₁)) ∧
      ((M.addChord d₁ d₂).face none ≠ (M.addChord d₁ d₂).face (some none)) ∧
      ((M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face none) = k₁ + 1) ∧
      ((M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face (some none)) =
        M.faceLen (M.face d₁) - k₁ + 1) ∧
      (∀ j, j < M.faceLen (M.face d₁) - k₁ →
        ((M.addChord d₁ d₂).φ ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) d₁))) ∧
      (∀ (w : ℕ → ℕ),
        (∑ f : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f)) +
          w (M.faceLen (M.face d₁)) =
        (∑ f : M.Face, w (M.faceLen f)) +
          w (k₁ + 1) + w (M.faceLen (M.face d₁) - k₁ + 1)) := by
  have hσ_some : ∀ a b : D, (M.addChord d₁ d₂).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
    intro a b
    change (insertBefore (insertBefore M.σ d₁) (some d₂)).SameCycle (some (some a)) (some (some b)) ↔ _
    rw [insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hσ_n : (M.addChord d₁ d₂).src none = (M.addChord d₁ d₂).src (some (some d₂)) :=
    (toOrbit_eq_iff _ _ _).mpr (insertBefore_sameCycle_none _ (some d₂))
  have hσ_sn : (M.addChord d₁ d₂).src (some none) = (M.addChord d₁ d₂).src (some (some d₁)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    change (insertBefore (insertBefore M.σ d₁) (some d₂)).SameCycle (some none) (some (some d₁))
    rw [insertBefore_sameCycle_some_iff]
    exact insertBefore_sameCycle_none M.σ d₁
  let ιV : M.Vert ≃ (M.addChord d₁ d₂).Vert :=
    Equiv.ofBijective
      (fun u => Quotient.liftOn u (fun x => (M.addChord d₁ d₂).src (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hσ_some a b).mpr hab)))
      ⟨fun u v h => by
        induction u using Quotient.ind with
        | _ a =>
          induction v using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.σ a b).mpr ((hσ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)),
       fun u => by
        induction u using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact ⟨M.src d₂, hσ_n.symm⟩
          · exact ⟨M.src d₁, hσ_sn.symm⟩
          · exact ⟨M.src x, rfl⟩⟩
  have hιV_src : ∀ x : D, ιV (M.src x) = (M.addChord d₁ d₂).src (some (some x)) := fun _ => rfl
  have hιV_adj : ∀ u v : M.Vert, (M.addChord d₁ d₂).graph.Adj (ιV u) (ιV v) ↔
      M.graph.Adj u v ∨ (u = M.src d₁ ∧ v = M.src d₂) ∨ (u = M.src d₂ ∧ v = M.src d₁) := by
    intro u v
    constructor
    · rintro ⟨hne', o, ho1, ho2⟩
      rcases o with _ | (_ | x)
      · right; right
        have h1 : (M.addChord d₁ d₂).src none = ιV (M.src d₂) := hσ_n
        have h2 : (M.addChord d₁ d₂).dst none = ιV (M.src d₁) := hσ_sn
        exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
      · right; left
        have h1 : (M.addChord d₁ d₂).src (some none) = ιV (M.src d₁) := hσ_sn
        have h2 : (M.addChord d₁ d₂).dst (some none) = ιV (M.src d₂) := hσ_n
        exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
      · left
        exact ⟨fun h => hne' (congrArg ιV h), x, ιV.injective ho1, ιV.injective ho2⟩
    · rintro (⟨hne', x, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨fun h => hne' (ιV.injective h), some (some x), rfl, rfl⟩
      · exact ⟨fun h => hsrc_ne (ιV.injective h), some none, hσ_sn, hσ_n⟩
      · exact ⟨fun h => hsrc_ne.symm (ιV.injective h), none, hσ_n, hσ_sn⟩
  have hconn' : (M.addChord d₁ d₂).IsConnected := by
    have : Nonempty (M.addChord d₁ d₂).Vert := ⟨ιV (M.src d₁)⟩
    refine ⟨⟨none⟩, ⟨?_⟩⟩
    intro a b
    obtain ⟨u, rfl⟩ := ιV.surjective a
    obtain ⟨v, rfl⟩ := ιV.surjective b
    let f : M.graph →g (M.addChord d₁ d₂).graph :=
      ⟨ιV, fun h => (hιV_adj _ _).mpr (Or.inl h)⟩
    exact (hg0.1.2 u v).map f
  have hg0' : (M.addChord d₁ d₂).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have hV := M.addChord_V d₁ d₂
    have hF := M.addChord_F d₁ d₂ hne hface
    have hE := M.addChord_E d₁ d₂
    have := hg0.2
    omega
  have hsimp' : (M.addChord d₁ d₂).IsSimple := by
    constructor
    · intro o
      rcases o with _ | (_ | x)
      · intro h; exact hsrc_ne.symm (ιV.injective (hσ_n.symm.trans (h.trans hσ_sn)))
      · intro h; exact hsrc_ne (ιV.injective (hσ_sn.symm.trans (h.trans hσ_n)))
      · intro h; exact hsimp.1 x (ιV.injective h)
    · intro a b hs ht
      rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
      · rfl
      · exact (hsrc_ne.symm (ιV.injective (hσ_n.symm.trans (hs.trans hσ_sn)))).elim
      · exfalso; apply hnadj; apply SimpleGraph.Adj.symm
        exact ⟨hsrc_ne.symm, y, (ιV.injective (hσ_n.symm.trans hs)).symm,
          (ιV.injective (hσ_sn.symm.trans ht)).symm⟩
      · exact (hsrc_ne (ιV.injective (hσ_sn.symm.trans (hs.trans hσ_n)))).elim
      · rfl
      · exfalso; apply hnadj
        exact ⟨hsrc_ne, y, (ιV.injective (hσ_sn.symm.trans hs)).symm,
          (ιV.injective (hσ_n.symm.trans ht)).symm⟩
      · exfalso; apply hnadj; apply SimpleGraph.Adj.symm
        exact ⟨hsrc_ne.symm, x, ιV.injective (hs.trans hσ_n),
          ιV.injective (show ιV (M.dst x) = ιV (M.src d₁) from ht.trans hσ_sn)⟩
      · exfalso; apply hnadj
        exact ⟨hsrc_ne, x, ιV.injective (hs.trans hσ_sn),
          ιV.injective (show ιV (M.dst x) = ιV (M.src d₂) from ht.trans hσ_n)⟩
      · exact congrArg (some ∘ some) (hsimp.2 x y (ιV.injective hs) (ιV.injective ht))
  -- Exact analysis of φ' = (M.addChord d₁ d₂).φ!
  let L := M.faceLen (M.face d₁)
  let φ' := (M.addChord d₁ d₂).φ
  have hφ'_step : ∀ x : D, φ' (some (some x)) =
      if M.φ x = d₁ then some none else if M.φ x = d₂ then none else some (some (M.φ x)) := by
    intro x
    rw [show φ' = insertBefore (insertBefore M.φ d₁) (some d₂) * Equiv.swap none (some none) from
      M.addChord_φ d₁ d₂ hne]
    have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some x)) = some (some x) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [Equiv.Perm.mul_apply, hsw]
    dsimp only [insertBefore]
    by_cases h1 : M.φ x = d₁
    · simp [h1]
    · by_cases h2 : M.φ x = d₂ <;> simp [h1, h2, hne.symm]
  have hφ'_none : φ' none = some (some d₁) := by
    rw [show φ' = _ from M.addChord_φ d₁ d₂ hne]; simp [insertBefore, hne]
  have hφ'_snone : φ' (some none) = some (some d₂) := by
    rw [show φ' = _ from M.addChord_φ d₁ d₂ hne]; simp [insertBefore]
  have hper := (M.faceLen_eq_min_period d₁).1
  have hmin := (M.faceLen_eq_min_period d₁).2
  -- Orbit A: none, d₁, φ d₁, ..., φ^(k₁-1) d₁ (length k₁ + 1)
  have hA_pow : ∀ j, j < k₁ → (φ' ^ (j + 1)) none = some (some ((M.φ ^ j) d₁)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hφ'_none
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hφ'_step]
      have hne1 : M.φ ((M.φ ^ j) d₁) ≠ d₁ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (j + 1) (by omega) (by omega)
      have hne2 : M.φ ((M.φ ^ j) d₁) ≠ d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1_eq]
        intro heq; have := (M.faceLen_pow_eq_iff d₁ (by omega) hk1_lt).mp heq; omega
      simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
  have hA_per : (φ' ^ (k₁ + 1)) none = none := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hprev := hA_pow (k₁ - 1) (by omega)
    rw [show k₁ - 1 + 1 = k₁ by omega] at hprev
    rw [hprev, hφ'_step]
    have hhit : M.φ ((M.φ ^ (k₁ - 1)) d₁) = d₂ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ - 1 + 1 = k₁ by omega]; exact hk1_eq
    simp [hhit, hne.symm]
  have hA_min : ∀ j, 0 < j → j < k₁ + 1 → (φ' ^ j) none ≠ none := by
    intro j hj0 hjl
    have := hA_pow (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this]; simp
  have hlenA : (M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face none) = k₁ + 1 := by
    obtain ⟨hp, hm⟩ := (M.addChord d₁ d₂).faceLen_eq_min_period none
    have hpos := (M.addChord d₁ d₂).faceLen_pos ((M.addChord d₁ d₂).face none)
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hA_min _ hpos hlt hp
    · exact hm (k₁ + 1) (by omega) hgt hA_per
  -- Orbit B: some none, d₂, φ d₂, ..., φ^(L - k₁ - 1) d₂ (length L - k₁ + 1)
  have hB_pow : ∀ j, j < L - k₁ → (φ' ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) d₁)) := by
    intro j
    induction j with
    | zero => intro _; simpa [hk1_eq] using hφ'_snone
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hφ'_step]
      have hne1 : M.φ ((M.φ ^ (k₁ + j)) d₁) ≠ d₁ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (k₁ + j + 1) (by omega) (by omega)
      have hne2 : M.φ ((M.φ ^ (k₁ + j)) d₁) ≠ d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1_eq]
        intro heq; have := (M.faceLen_pow_eq_iff d₁ (by omega) hk1_lt).mp heq; omega
      rw [if_neg hne1, if_neg hne2]
      congr 2; rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + j + 1 = k₁ + (j + 1) by omega]
  have hB_per : (φ' ^ (L - k₁ + 1)) (some none) = some none := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hprev := hB_pow (L - k₁ - 1) (by omega)
    rw [show L - k₁ - 1 + 1 = L - k₁ by omega] at hprev
    rw [hprev, hφ'_step]
    have hhit : M.φ ((M.φ ^ (k₁ + (L - k₁ - 1))) d₁) = d₁ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + (L - k₁ - 1) + 1 = L by omega]; exact hper
    simp [hhit]
  have hB_min : ∀ j, 0 < j → j < L - k₁ + 1 → (φ' ^ j) (some none) ≠ some none := by
    intro j hj0 hjl
    have := hB_pow (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this]; simp
  have hlenB : (M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face (some none)) = L - k₁ + 1 := by
    obtain ⟨hp, hm⟩ := (M.addChord d₁ d₂).faceLen_eq_min_period (some none)
    have hpos := (M.addChord d₁ d₂).faceLen_pos ((M.addChord d₁ d₂).face (some none))
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hB_min _ hpos hlt hp
    · exact hm (L - k₁ + 1) (by omega) hgt hB_per
  have hfA_ne_fB : (M.addChord d₁ d₂).face none ≠ (M.addChord d₁ d₂).face (some none) := by
    intro heq
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
    have hmul : ∀ q : ℕ, (φ' ^ ((k₁ + 1) * q)) none = none := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hA_per, ih]
    have hmod : (φ' ^ (m % (k₁ + 1))) none = some none := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m (k₁ + 1), add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases h0 : m % (k₁ + 1) = 0
    · simp [h0] at hmod
    · have hlt := Nat.mod_lt m (by omega : 0 < k₁ + 1)
      have hs := hA_pow (m % (k₁ + 1) - 1) (by omega)
      rw [show m % (k₁ + 1) - 1 + 1 = m % (k₁ + 1) by omega, hmod] at hs
      cases hs
  -- All other faces f ≠ M.face d₁ are untouched!
  have hother_pow : ∀ x : D, M.face x ≠ M.face d₁ →
      ∀ n : ℕ, (φ' ^ n) (some (some x)) = some (some ((M.φ ^ n) x)) := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ'_step]
      have hne1 : M.φ ((M.φ ^ n) x) ≠ d₁ := by
        intro h; apply hx
        have h1 := congrArg M.face h
        rw [M.face_φ] at h1
        exact (toOrbit_pow M.φ n x).symm.trans h1
      have hne2 : M.φ ((M.φ ^ n) x) ≠ d₂ := by
        intro h; apply hx
        have h1 := (congrArg M.face h).trans hface.symm
        rw [M.face_φ] at h1
        exact (toOrbit_pow M.φ n x).symm.trans h1
      simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
  have hother_same : ∀ x y : D, M.face x ≠ M.face d₁ →
      (φ'.SameCycle (some (some x)) (some (some y)) ↔ M.φ.SameCycle x y) := by
    intro x y hx
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨n, hn⟩; rw [hother_pow x hx n] at hn; exact ⟨n, Option.some.inj (Option.some.inj hn)⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [hother_pow x hx n, hn]⟩
  have hother_ne_AB : ∀ x : D, M.face x ≠ M.face d₁ →
      (M.addChord d₁ d₂).face (some (some x)) ≠ (M.addChord d₁ d₂).face none ∧
      (M.addChord d₁ d₂).face (some (some x)) ≠ (M.addChord d₁ d₂).face (some none) := by
    intro x hx
    constructor
    · intro heq
      obtain ⟨n, _, hn⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
      rw [hother_pow x hx n] at hn; cases hn
    · intro heq
      obtain ⟨n, _, hn⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
      rw [hother_pow x hx n] at hn; cases hn
  -- Every dart in M.face d₁ ends up in face none or face (some none).
  have hd1_in_AB : ∀ x : D, M.face x = M.face d₁ →
      (M.addChord d₁ d₂).face (some (some x)) = (M.addChord d₁ d₂).face none ∨
      (M.addChord d₁ d₂).face (some (some x)) = (M.addChord d₁ d₂).face (some none) := by
    intro x hx
    have hsame : M.φ.SameCycle d₁ x := ((toOrbit_eq_iff M.φ x d₁).mp hx).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq M.φ hsame
    have hmul : ∀ q : ℕ, (M.φ ^ (L * q)) d₁ = d₁ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (M.φ ^ (m % L)) d₁ = x := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m L, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    have hlt : m % L < L := Nat.mod_lt m (M.faceLen_pos (M.face d₁))
    by_cases hk : m % L < k₁
    · left
      have h1 := hA_pow (m % L) hk
      rw [hmod] at h1
      rw [← h1]; exact toOrbit_pow φ' (m % L + 1) none
    · right
      have h1 := hB_pow (m % L - k₁) (by omega)
      rw [show k₁ + (m % L - k₁) = m % L by omega, hmod] at h1
      rw [← h1]; exact toOrbit_pow φ' (m % L - k₁ + 1) (some none)
  -- Bijection on untouched faces.
  let fA := (M.addChord d₁ d₂).face none
  let fB := (M.addChord d₁ d₂).face (some none)
  have hout_ne : ∀ f : {f : M.Face // f ≠ M.face d₁}, M.face f.1.out ≠ M.face d₁ := fun f => by
    simpa [face, toOrbit] using f.2
  let eF : {f : M.Face // f ≠ M.face d₁} ≃
      {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB} :=
    Equiv.ofBijective
      (fun f => ⟨(M.addChord d₁ d₂).face (some (some f.1.out)), hother_ne_AB f.1.out (hout_ne f)⟩)
      ⟨by
        intro f1 f2 h
        apply Subtype.ext
        have hsc := (hother_same f1.1.out f2.1.out (hout_ne f1)).mp
          ((toOrbit_eq_iff φ' _ _).mp (congrArg Subtype.val h))
        have h1 : M.face f1.1.out = f1.1 := Quotient.out_eq f1.1
        have h2 : M.face f2.1.out = f2.1 := Quotient.out_eq f2.1
        rw [← h1, ← h2]
        exact (toOrbit_eq_iff M.φ _ _).mpr hsc,
       by
        rintro ⟨f', hfA, hfB⟩
        induction f' using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact (hfA rfl).elim
          · exact (hfB rfl).elim
          · have hx : M.face x ≠ M.face d₁ := fun h => by
              rcases hd1_in_AB x h with h1 | h2
              · exact hfA h1
              · exact hfB h2
            refine ⟨⟨M.face x, hx⟩, Subtype.ext ?_⟩
            have hsame : M.φ.SameCycle (M.face x).out x :=
              (toOrbit_eq_iff M.φ _ _).mp (Quotient.out_eq (M.face x))
            exact (toOrbit_eq_iff φ' _ _).mpr ((hother_same _ x (hout_ne ⟨M.face x, hx⟩)).mpr hsame)⟩
  have heF_len : ∀ f : {f : M.Face // f ≠ M.face d₁},
      (M.addChord d₁ d₂).faceLen (eF f).1 = M.faceLen f.1 := by
    intro f
    have hfx : M.face f.1.out = f.1 := Quotient.out_eq f.1
    let s1 := Finset.univ.filter fun y : D => M.face y = f.1
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addChord d₁ d₂).face o = (eF f).1
    have hbij : s2 = s1.image (fun y => some (some y)) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases o with _ | (_ | y)
      · constructor
        · intro h; exact ((eF f).2.1 h.symm).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact ((eF f).2.2 h.symm).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h
          have hsc := (hother_same f.1.out y (hout_ne f)).mp ((toOrbit_eq_iff φ' _ _).mp h.symm)
          exact ⟨y, ((toOrbit_eq_iff M.φ _ _).mpr hsc.symm).trans hfx, rfl⟩
        · rintro ⟨z, hz, h⟩; cases h
          have hsc : M.φ.SameCycle f.1.out y :=
            (toOrbit_eq_iff M.φ _ _).mp (hfx.trans hz.symm)
          exact ((toOrbit_eq_iff φ' _ _).mpr ((hother_same f.1.out y (hout_ne f)).mpr hsc)).symm
    dsimp only [faceLen]
    change s2.card = s1.card
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
  have hsum : ∀ (w : ℕ → ℕ),
      (∑ f : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f)) +
        w (M.faceLen (M.face d₁)) =
      (∑ f : M.Face, w (M.faceLen f)) +
        w (k₁ + 1) + w (M.faceLen (M.face d₁) - k₁ + 1) := by
    intro w
    have hsum1 : ∑ f : M.Face, w (M.faceLen f) =
        w (M.faceLen (M.face d₁)) +
        ∑ f : {f : M.Face // f ≠ M.face d₁}, w (M.faceLen f.1) := by
      rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.faceLen f)) (Finset.mem_univ (M.face d₁))]
      congr 1
      rw [Finset.sum_subtype (Finset.univ.erase (M.face d₁))
        (p := fun f => f ≠ M.face d₁) (fun x => by simp)]
    have hsum2 : ∑ f' : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f') =
        w ((M.addChord d₁ d₂).faceLen fA) + w ((M.addChord d₁ d₂).faceLen fB) +
        ∑ f' : {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB},
          w ((M.addChord d₁ d₂).faceLen f'.1) := by
      have hfB_mem : fB ∈ (Finset.univ : Finset (M.addChord d₁ d₂).Face).erase fA :=
        Finset.mem_erase.mpr ⟨hfA_ne_fB.symm, Finset.mem_univ fB⟩
      rw [← Finset.add_sum_erase Finset.univ (fun f' => w ((M.addChord d₁ d₂).faceLen f')) (Finset.mem_univ fA),
        ← Finset.add_sum_erase _ (fun f' => w ((M.addChord d₁ d₂).faceLen f')) hfB_mem, ← add_assoc]
      congr 1
      rw [Finset.sum_subtype ((Finset.univ.erase fA).erase fB)
        (p := fun f' => f' ≠ fA ∧ f' ≠ fB) (fun x => by simp [and_comm])]
    have hsum_eq : ∑ f' : {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB},
          w ((M.addChord d₁ d₂).faceLen f'.1) =
        ∑ f : {f : M.Face // f ≠ M.face d₁}, w (M.faceLen f.1) := by
      rw [← Equiv.sum_comp eF]
      exact Finset.sum_congr rfl (fun f _ => by rw [heF_len f])
    rw [hsum1, hsum2, hsum_eq]
    dsimp only [fA, fB]
    rw [hlenA, hlenB]
    dsimp only [L]
    omega
  refine ⟨hg0', hsimp', ιV, hιV_src, hσ_sn.symm, hσ_n.symm, hιV_adj, hfA_ne_fB, hlenA, hlenB, hB_pow, hsum⟩

end
end DartMap

-- ============================================================================
-- Section 4: Minor Contraction, Simplification, and Triangulation
-- ============================================================================

namespace Triangulate
noncomputable section
open scoped Classical
open PermCycles GridDartMap DartMap

-- Helper: contracting connected fibers of a surjection onto V preserves genus 0.
lemma contract_partition {V : Type} [Fintype V] (hV2 : 2 ≤ Fintype.card V)
    {D : Type} [Fintype D] (M : DartMap D) (hg0 : M.IsGenusZero)
    (q : M.Vert → V) (hq_surj : Function.Surjective q)
    (hfib : ∀ v : V, (M.graph.induce {u : M.Vert | q u = v}).Connected) :
    ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
      M'.IsGenusZero ∧
      ∃ (e : V ≃ M'.Vert),
        ∀ a b : M.Vert, M.graph.Adj a b → q a ≠ q b → M'.graph.Adj (e (q a)) (e (q b)) := by
  generalize hn : M.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hinj : Function.Injective q
    · let e : V ≃ M.Vert := (Equiv.ofBijective q ⟨hinj, hq_surj⟩).symm
      have heq : ∀ u : M.Vert, e (q u) = u := fun u =>
        (Equiv.ofBijective q ⟨hinj, hq_surj⟩).symm_apply_apply u
      exact ⟨D, inferInstance, M, hg0, e, fun a b hab _ => by rw [heq a, heq b]; exact hab⟩
    · have hex_pair : ∃ u₁ u₂ : M.Vert, u₁ ≠ u₂ ∧ q u₁ = q u₂ := by
        by_contra h
        push Not at h
        exact hinj (fun a b hab => by_contra fun hne => h a b hne hab)
      obtain ⟨u₁, u₂, hu_ne, hu_q⟩ := hex_pair
      let v₀ := q u₁
      obtain ⟨w⟩ := (hfib v₀).preconnected ⟨u₁, rfl⟩ ⟨u₂, hu_q.symm⟩
      have hex_adj : ∃ a b : M.Vert, a ≠ b ∧ q a = v₀ ∧ q b = v₀ ∧ M.graph.Adj a b := by
        cases w with
        | nil => exact (hu_ne rfl).elim
        | @cons _ y _ hadj _ =>
          exact ⟨u₁, y.1, fun h => hadj.ne (Subtype.ext h), rfl, y.2, hadj⟩
      obtain ⟨a₀, b₀, hab_ne, hqa₀, hqb₀, hadj₀⟩ := hex_adj
      obtain ⟨_, d, hd_src, hd_dst⟩ := hadj₀
      have hd_ne : M.src d ≠ M.dst d := by rw [hd_src, hd_dst]; exact hab_ne
      have hq_d : q (M.src d) = q (M.dst d) := by rw [hd_src, hd_dst, hqa₀, hqb₀]
      -- Show 4 ≤ Fintype.card D using 3 distinct vertices in M.
      have hcard4 : 4 ≤ Fintype.card D := by
        have hex_v : ∃ v₁ : V, v₁ ≠ v₀ := by
          by_contra hall; push Not at hall
          have hle : Fintype.card V ≤ 1 := by
            have := Fintype.card_le_of_injective (fun v : V => (⟨v, hall v⟩ : ({v₀} : Set V)))
              (fun x y h => congrArg Subtype.val h)
            simpa using this
          omega
        obtain ⟨v₁, hv₁⟩ := hex_v
        obtain ⟨c₀, hqc₀⟩ := hq_surj v₁
        have h3V : 3 ≤ Fintype.card M.Vert := by
          have hsub : ({a₀, b₀, c₀} : Finset M.Vert).card ≤ Fintype.card M.Vert := Finset.card_le_univ _
          have hca : c₀ ≠ a₀ := fun h => hv₁ (by rw [← hqc₀, h, hqa₀])
          have hcb : c₀ ≠ b₀ := fun h => hv₁ (by rw [← hqc₀, h, hqb₀])
          have hc : ({a₀, b₀, c₀} : Finset M.Vert).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hcb.symm]
            · simp [hab_ne, hca.symm]
          omega
        have hleD : Fintype.card M.Vert ≤ Fintype.card D :=
          Fintype.card_le_of_surjective M.src (fun u => by
            induction u using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
        have h2E := M.two_mul_E
        omega
      obtain ⟨hconn₁, hV₁, hF₁, hE₁, p, hp_surj, hp_src, hp_eq⟩ :=
        M.contractEdge_properties d hg0.1 hd_ne hcard4
      let M₁ := M.contractEdge d
      have hg0₁ : M₁.IsGenusZero := ⟨hconn₁, by have := hg0.2; dsimp only [M₁]; omega⟩
      let q₁ : M₁.Vert → V := fun u => q (Classical.choose (hp_surj u))
      have hq₁_comp : ∀ u : M.Vert, q₁ (p u) = q u := by
        intro u
        have hpu : p (Classical.choose (hp_surj (p u))) = p u :=
          Classical.choose_spec (hp_surj (p u))
        rcases (hp_eq _ _).mp hpu with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg q h
        · dsimp [q₁]; rw [h1, h2]; exact hq_d
        · dsimp [q₁]; rw [h1, h2]; exact hq_d.symm
      have hq₁_surj : Function.Surjective q₁ := fun v => by
        obtain ⟨u, hu⟩ := hq_surj v
        exact ⟨p u, (hq₁_comp u).trans hu⟩
      have hadj_push : ∀ x y : M.Vert, M.graph.Adj x y → p x ≠ p y → M₁.graph.Adj (p x) (p y) := by
        intro x y hxy hpne
        obtain ⟨_, e, hes, het⟩ := hxy
        have he_ne : e ≠ d ∧ e ≠ M.α d := by
          constructor
          · rintro rfl; exact hpne ((hp_eq x y).mpr (Or.inr (Or.inl ⟨hes.symm, het.symm⟩)))
          · rintro rfl
            exact hpne ((hp_eq x y).mpr (Or.inr (Or.inr
              ⟨by simpa [dst] using hes.symm, by simpa [dst, M.α_sq] using het.symm⟩)))
        refine ⟨hpne, ⟨e, he_ne⟩, (hp_src ⟨e, he_ne⟩).symm.trans (congrArg p hes), ?_⟩
        have hα : M₁.α ⟨e, he_ne⟩ = ⟨M.α e,
            ⟨fun h => he_ne.2 (M.α.injective (h.trans (M.α_sq d).symm)),
             fun h => he_ne.1 (M.α.injective h)⟩⟩ := rfl
        change M₁.src (M₁.α ⟨e, he_ne⟩) = p y
        rw [hα, ← hp_src]
        exact congrArg p het
      have hfib₁ : ∀ v : V, (M₁.graph.induce {u : M₁.Vert | q₁ u = v}).Connected := by
        intro v
        have hne : Nonempty {u : M₁.Vert | q₁ u = v} := by
          obtain ⟨⟨x, hx⟩⟩ := (hfib v).nonempty
          exact ⟨⟨p x, (hq₁_comp x).trans hx⟩⟩
        refine ⟨?_⟩
        rintro ⟨u, hu⟩ ⟨w, hw⟩
        obtain ⟨x, rfl⟩ := hp_surj u
        obtain ⟨y, rfl⟩ := hp_surj w
        have hx : q x = v := (hq₁_comp x).symm.trans hu
        have hy : q y = v := (hq₁_comp y).symm.trans hw
        obtain ⟨wk⟩ := (hfib v).preconnected ⟨x, hx⟩ ⟨y, hy⟩
        have liftWalk : ∀ {s t : {z : M.Vert | q z = v}},
            (M.graph.induce {z : M.Vert | q z = v}).Walk s t →
            (M₁.graph.induce {z : M₁.Vert | q₁ z = v}).Reachable
              ⟨p s.1, (hq₁_comp s.1).trans s.2⟩ ⟨p t.1, (hq₁_comp t.1).trans t.2⟩ := by
          intro s t wk'
          induction wk' with
          | nil => exact .rfl
          | @cons a b c hab _ ihw =>
            by_cases hpab : p a.1 = p b.1
            · have heq : (⟨p a.1, (hq₁_comp a.1).trans a.2⟩ : {z : M₁.Vert | q₁ z = v}) =
                  ⟨p b.1, (hq₁_comp b.1).trans b.2⟩ := Subtype.ext hpab
              rw [heq]; exact ihw
            · have hadj' : (M₁.graph.induce {z : M₁.Vert | q₁ z = v}).Adj
                  ⟨p a.1, (hq₁_comp a.1).trans a.2⟩ ⟨p b.1, (hq₁_comp b.1).trans b.2⟩ :=
                hadj_push a.1 b.1 hab hpab
              exact hadj'.reachable.trans ihw
        exact liftWalk wk
      obtain ⟨D', hF', M', hg0', e, he⟩ :=
        ih M₁.V (by dsimp only [M₁]; omega) M₁ hg0₁ q₁ hq₁_surj hfib₁ rfl
      refine ⟨D', hF', M', hg0', e, fun a b hab hqne => ?_⟩
      have hpne : p a ≠ p b := fun h => hqne (by rw [← hq₁_comp a, ← hq₁_comp b, h])
      have h1 := he (p a) (p b) (hadj_push a b hab hpne) (by rw [hq₁_comp, hq₁_comp]; exact hqne)
      rwa [hq₁_comp, hq₁_comp] at h1

theorem exists_genusZero_of_minorModel {V : Type} [Fintype V] {G : SimpleGraph V}
    (hV3 : 3 ≤ Fintype.card V) {r : ℕ}
    (MM : MinorModel G (GridGraph (2 * r + 1) (2 * r + 1))) :
    ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
      M.IsGenusZero ∧
      ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v → M.graph.Adj (e u) (e v) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n := 2 * r + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨B, hB_sub, hB_conn, hB_disj, hB_cover⟩ :=
    BranchPartition.extend (GridGraph n n) (gridGraph_connected n n)
      MM.branch MM.branch_connected MM.branches_disjoint
  obtain ⟨q₀, hq₀_surj, hq₀_iff⟩ :=
    BranchPartition.quotient (GridGraph n n) B hB_conn hB_disj hB_cover
  let M₀ := gridMap n n
  let gV : M₀.Vert ≃ Fin (n + 1) × Fin (n + 1) := gridVertEquiv hn
  let q : M₀.Vert → V := q₀ ∘ gV
  have hq_surj : Function.Surjective q := hq₀_surj.comp gV.surjective
  have hfib : ∀ v : V, (M₀.graph.induce {u : M₀.Vert | q u = v}).Connected := by
    intro v
    let iso : M₀.graph.induce {u : M₀.Vert | q u = v} ≃g (GridGraph n n).induce (B v) :=
      { toFun := fun u => ⟨gV u.1, (hq₀_iff (gV u.1) v).mp u.2⟩
        invFun := fun w => ⟨gV.symm w.1, by
          show q₀ (gV (gV.symm w.1)) = v
          rw [gV.apply_symm_apply]
          exact (hq₀_iff w.1 v).mpr w.2⟩
        left_inv := fun u => Subtype.ext (gV.symm_apply_apply u.1)
        right_inv := fun w => Subtype.ext (gV.apply_symm_apply w.1)
        map_rel_iff' := fun {a b} => (gridMap_graph_iso hn a.1 b.1).symm }
    exact iso.connected_iff.mpr (hB_conn v)
  obtain ⟨D', hF', M', hg0', e, he⟩ :=
    contract_partition (by omega) M₀ (gridMap_isGenusZero hn hn) q hq_surj hfib
  refine ⟨D', hF', M', hg0', e, fun u v huv => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := MM.adjacency u v huv
  have hqa : q (gV.symm a) = u := by
    show q₀ (gV (gV.symm a)) = u
    rw [gV.apply_symm_apply]
    exact (hq₀_iff a u).mpr (hB_sub u ha)
  have hqb : q (gV.symm b) = v := by
    show q₀ (gV (gV.symm b)) = v
    rw [gV.apply_symm_apply]
    exact (hq₀_iff b v).mpr (hB_sub v hb)
  have hadj₀ : M₀.graph.Adj (gV.symm a) (gV.symm b) :=
    (gridMap_graph_iso hn (gV.symm a) (gV.symm b)).mpr (by simpa [gV] using hab)
  have h1 := he (gV.symm a) (gV.symm b) hadj₀ (by rw [hqa, hqb]; exact huv.ne)
  rwa [hqa, hqb] at h1

-- Removing all self-loops and parallel edges preserves genus 0, vertex set, and simple graph.
theorem exists_simple_genusZero {D : Type} [Fintype D] (M : DartMap D)
    (hg0 : M.IsGenusZero) (hV3 : 3 ≤ M.V) :
    ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
      M'.IsGenusZero ∧ M'.IsSimple ∧
      ∃ (e : M.Vert ≃ M'.Vert), ∀ u v : M.Vert, M.graph.Adj u v ↔ M'.graph.Adj (e u) (e v) := by
  generalize hk : Fintype.card D = k
  induction k using Nat.strong_induction_on generalizing D with
  | h k ih =>
    by_cases hsimp : M.IsSimple
    · exact ⟨D, inferInstance, M, hg0, hsimp, Equiv.refl _, fun _ _ => Iff.rfl⟩
    · have hex_red : ∃ d : D, M.src d = M.dst d ∨
          ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d := by
        by_contra hno
        push Not at hno
        apply hsimp
        refine ⟨fun d => (hno d).1, fun d₁ d₂ hs ht => ?_⟩
        by_contra hne
        by_cases hα : d₂ = M.α d₁
        · exact (hno d₁).1 (hs.trans (by rw [hα]; rfl))
        · exact (hno d₁).2 d₂ (Ne.symm hne) hα hs.symm ht.symm
      obtain ⟨d, hkeep⟩ := hex_red
      obtain ⟨hg0₁, ι, _, hι_adj⟩ := M.deleteEdge_redundant d hg0 hkeep (by omega)
      have hcard_lt : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} < k := by
        have := M.contractEdge_card d; omega
      have hV₁ : 3 ≤ (M.deleteEdge d).V := by
        rw [DartMap.V, numCycles_eq_card, Fintype.card_congr ι]
        rw [DartMap.V, numCycles_eq_card] at hV3
        exact hV3
      obtain ⟨D', hF', M', hg0', hsimp', e', he'⟩ :=
        ih _ hcard_lt (M.deleteEdge d) hg0₁ hV₁ rfl
      refine ⟨D', hF', M', hg0', hsimp', ι.symm.trans e', fun u v => ?_⟩
      change M.graph.Adj u v ↔ M'.graph.Adj (e' (ι.symm u)) (e' (ι.symm v))
      rw [← he' (ι.symm u) (ι.symm v), hι_adj (ι.symm u) (ι.symm v),
        ι.apply_symm_apply, ι.apply_symm_apply]

-- Face potential for triangulation induction.
def facePot (L : ℕ) : ℕ := if L ≤ 3 then 0 else 3 ^ (L - 3)

def mapPot {D : Type} [Fintype D] (M : DartMap D) : ℕ :=
  ∑ f : M.Face, facePot (M.faceLen f)

lemma addLeaf_sum_faceWeight {D : Type} [Fintype D] (M : DartMap D) (d : D)
    (ιF : M.Face ≃ (M.addLeaf d).Face)
    (hlen_ne : ∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f)
    (hlen_eq : (M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2)
    (w : ℕ → ℕ) :
    (∑ f' : (M.addLeaf d).Face, w ((M.addLeaf d).faceLen f')) + w (M.faceLen (M.face d)) =
      (∑ f : M.Face, w (M.faceLen f)) + w (M.faceLen (M.face d) + 2) := by
  rw [← Equiv.sum_comp ιF]
  rw [← Finset.add_sum_erase Finset.univ (fun f => w ((M.addLeaf d).faceLen (ιF f)))
    (Finset.mem_univ (M.face d))]
  rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.faceLen f))
    (Finset.mem_univ (M.face d))]
  have hrest : ∑ f ∈ Finset.univ.erase (M.face d), w ((M.addLeaf d).faceLen (ιF f)) =
      ∑ f ∈ Finset.univ.erase (M.face d), w (M.faceLen f) :=
    Finset.sum_congr rfl fun f hf => by rw [hlen_ne f (Finset.mem_erase.mp hf).1]
  rw [hlen_eq, hrest]
  omega

-- Every simple genus-0 dart map with V >= 3 embeds into a simple triangulation!
theorem exists_triangulation_containing {D : Type} [Fintype D] (M : DartMap D)
    (hg0 : M.IsGenusZero) (hsimp : M.IsSimple) (hV3 : 3 ≤ M.V) :
    ∃ (D' : Type) (_ : Fintype D') (T : DartMap D'),
      T.IsTriangulation ∧
      ∃ (ι : M.Vert ↪ T.Vert), ∀ u v : M.Vert, M.graph.Adj u v → T.graph.Adj (ι u) (ι v) := by
  generalize hp : mapPot M = P
  induction P using Nat.strong_induction_on generalizing D with
  | h P ih =>
    by_cases hall : ∀ f : M.Face, M.faceLen f ≤ 3
    · exact ⟨D, inferInstance, M, M.isTriangulation_of_faceLen_le_three hg0 hsimp hV3 hall,
        Function.Embedding.refl _, fun _ _ h => h⟩
    · push Not at hall
      obtain ⟨f₀, hf₀⟩ := hall
      -- Pick a dart d₀ on face f₀.
      have hex_d0 : ∃ d₀ : D, M.face d₀ = f₀ := by
        induction f₀ using Quotient.ind with | _ x => exact ⟨x, rfl⟩
      obtain ⟨d₀, hd₀_face⟩ := hex_d0
      let L := M.faceLen f₀
      have hL4 : 4 ≤ L := hf₀
      -- Helper: one reduction step lowers mapPot strictly while embedding M.Vert into M'.Vert.
      suffices hstep : ∃ (D₁ : Type) (_ : Fintype D₁) (M₁ : DartMap D₁),
          M₁.IsGenusZero ∧ M₁.IsSimple ∧ 3 ≤ M₁.V ∧ mapPot M₁ < mapPot M ∧
          ∃ (ι₁ : M.Vert ↪ M₁.Vert), ∀ u v : M.Vert, M.graph.Adj u v → M₁.graph.Adj (ι₁ u) (ι₁ v) by
        obtain ⟨D₁, hF₁, M₁, hg0₁, hsimp₁, hV₁, hpot₁, ι₁, hι₁⟩ := hstep
        obtain ⟨D', hF', T, hT, ι₂, hι₂⟩ := ih (mapPot M₁) (by omega) M₁ hg0₁ hsimp₁ hV₁ rfl
        exact ⟨D', hF', T, hT, ι₁.trans ι₂, fun u v h => hι₂ _ _ (hι₁ u v h)⟩
      -- Case 1: L >= 6 -> addLeaf + 1 addChord at distance 4.
      by_cases hL6 : 6 ≤ L
      · have hex_d' : ∃ d' : D, M.face d' = f₀ ∧ M.src d' ≠ M.src ((M.φ ^ 3) d') := by
          by_cases h03 : M.src d₀ ≠ M.src ((M.φ ^ 3) d₀)
          · exact ⟨d₀, hd₀_face, h03⟩
          · push Not at h03
            refine ⟨M.φ d₀, (M.face_φ d₀).trans hd₀_face, ?_⟩
            intro h14
            have hsrc : M.src d₀ = M.src ((M.φ ^ 3) d₀) := h03
            have hdst : M.dst d₀ = M.dst ((M.φ ^ 3) d₀) := by
              rw [← M.src_φ d₀, ← M.src_φ ((M.φ ^ 3) d₀)]
              have heq : M.φ ((M.φ ^ 3) d₀) = (M.φ ^ 3) (M.φ d₀) := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ]
              rw [heq]; exact h14
            have hd_eq : d₀ = (M.φ ^ 3) d₀ := hsimp.2 d₀ ((M.φ ^ 3) d₀) hsrc hdst
            have h30 := (M.faceLen_pow_eq_iff d₀ (i := 0) (j := 3) (by rw [hd₀_face]; omega)
              (by rw [hd₀_face]; omega)).mp (by simpa using hd_eq)
            omega
        obtain ⟨d', hd'_face, hd'_ne3⟩ := hex_d'
        have hLd' : M.faceLen (M.face d') = L := by rw [hd'_face]
        let M₁ := M.addLeaf d'
        obtain ⟨hg0₁, hsimp₁, ιV₁, ιF₁, hιV₁_src, hιV₁_ne, hιV₁_adj, hw₁_adj,
          hιF₁_face, hφ₁_n, _, hlen₁_ne, hlen₁_eq⟩ := M.addLeaf_properties d' hg0 hsimp
        have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot (L + 2) := by
          simpa [mapPot, hLd'] using addLeaf_sum_faceWeight M d' ιF₁ hlen₁_ne hlen₁_eq facePot
        let d₂ : Option (Option D) := some (some ((M.φ ^ 3) d'))
        have hface₁ : M₁.face none = M₁.face d₂ := by
          rw [hφ₁_n, ← hιF₁_face ((M.φ ^ 3) d')]
          exact congrArg ιF₁ (toOrbit_pow M.φ 3 d').symm
        have hpow₁ : (M₁.φ ^ 4) none = d₂ := M.addLeaf_φ_pow d' 3 (by omega)
        have hsrc_ne₁ : M₁.src none ≠ M₁.src d₂ := by
          rw [← hιV₁_src]; exact (hιV₁_ne _).symm
        have hnadj₁ : ¬ M₁.graph.Adj (M₁.src none) (M₁.src d₂) := by
          rw [← hιV₁_src, hw₁_adj]; exact hd'_ne3.symm
        have hlen₁_n : M₁.faceLen (M₁.face none) = L + 2 := by
          rw [hφ₁_n, hlen₁_eq, hLd']
        let M₂ := M₁.addChord none d₂
        obtain ⟨hg0₂, hsimp₂, ιV₂, _, _, _, hιV₂_adj, _, _, _, _, hsum₂⟩ :=
          M₁.addChord_properties none d₂ hg0₁ hsimp₁ hface₁ (by simp [d₂]) hsrc_ne₁ hnadj₁
            (k₁ := 4) (by omega) (by rw [hlen₁_n]; omega) hpow₁
        have hpot₂ : mapPot M₂ + facePot (L + 2) =
            mapPot M₁ + facePot 5 + facePot (L - 1) := by
          have h := hsum₂ facePot
          rw [hlen₁_n, show L + 2 - 4 + 1 = L - 1 by omega] at h
          exact h
        have hdrop : facePot 5 + facePot (L - 1) < facePot L := by
          have hp5 : facePot 5 = 9 := by decide
          have hpL1 : facePot (L - 1) = 3 ^ (L - 4) := by
            simp [facePot, show ¬ (L - 1 ≤ 3) by omega, show L - 1 - 3 = L - 4 by omega]
          have hpL : facePot L = 3 ^ (L - 3) := by
            simp [facePot, show ¬ (L ≤ 3) by omega]
          have h3eq : 3 ^ (L - 3) = 3 * 3 ^ (L - 4) := by
            rw [show L - 3 = (L - 4) + 1 by omega, pow_succ, mul_comm]
          have h9le : 9 ≤ 3 ^ (L - 4) := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ (L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hV₂ : 3 ≤ M₂.V := by
          rw [M₁.addChord_V, M.addLeaf_V]; omega
        exact ⟨_, inferInstance, M₂, hg0₂, hsimp₂, hV₂, by omega,
          ιV₁.trans ιV₂.toEmbedding,
          fun u v huv => (hιV₂_adj _ _).mpr (Or.inl (hιV₁_adj u v huv))⟩
      -- Case 2 & 3: L ∈ {4, 5}.
      · have hL45 : L = 4 ∨ L = 5 := by omega
        -- Check whether any distance-2 vertices coincide around f₀.
        by_cases hrep : ∃ i : ℕ, i < L ∧ M.src ((M.φ ^ i) d₀) = M.src ((M.φ ^ (i + 2)) d₀)
        · -- Case 2: distance-2 repeat -> degree-1 vertex at y = φ d', addChord y (φ^3 d')!
          obtain ⟨i, _, hi⟩ := hrep
          let d' := (M.φ ^ i) d₀
          have hd'_face : M.face d' = f₀ := (toOrbit_pow M.φ i d₀).trans hd₀_face
          have hLd' : M.faceLen (M.face d') = L := by rw [hd'_face]
          have hsrc02 : M.src d' = M.src ((M.φ ^ 2) d') := by
            rw [add_comm, pow_add, Equiv.Perm.mul_apply] at hi
            exact hi
          let y := M.φ d'
          let z := (M.φ ^ 2) d'
          let u := (M.φ ^ 3) d'
          have hy_α : y = M.α d' := by
            apply hsimp.2
            · exact M.src_φ d'
            · change M.dst (M.φ d') = M.src (M.α (M.α d'))
              rw [M.α_sq, ← M.src_φ (M.φ d')]
              have h2 : M.φ (M.φ d') = (M.φ ^ 2) d' := by simp [pow_succ, Equiv.Perm.mul_apply]
              rw [h2]; exact hsrc02.symm
          have hσy : M.σ y = y := by
            have : M.φ d' = M.σ (M.α d') := rfl
            rw [← hy_α] at this
            exact this.symm
          have huniq_y : ∀ w : D, M.src w = M.src y → w = y := fun w hw =>
            fix_orbit_unique M.σ hσy ((toOrbit_eq_iff M.σ y w).mp hw.symm)
          have hy_face : M.face y = f₀ := (M.face_φ d').trans hd'_face
          have hu_face : M.face u = f₀ := (toOrbit_pow M.φ 3 d').trans hd'_face
          have hface_yu : M.face y = M.face u := hy_face.trans hu_face.symm
          have hyu_pow : (M.φ ^ 2) y = u := by
            dsimp [y, u]; rw [← Equiv.Perm.mul_apply, ← pow_succ]
          have hy_ne_u : y ≠ u := by
            intro h
            have h13 := (M.faceLen_pow_eq_iff d' (i := 1) (j := 3) (by rw [hLd']; omega)
              (by rw [hLd']; omega)).mp (by simpa [y, u] using h)
            omega
          have hsrc_yu : M.src y ≠ M.src u := fun h => hy_ne_u (huniq_y u h.symm).symm
          have hnadj_yu : ¬ M.graph.Adj (M.src y) (M.src u) := by
            rintro ⟨_, w, hws, hwt⟩
            have hwy : w = y := huniq_y w hws
            subst hwy
            have hdst_y : M.dst y = M.src z := by
              rw [hy_α, dst, M.α_sq]; exact hsrc02
            have hdst_z : M.dst z = M.src u := by
              rw [← M.src_φ z]; rfl
            exact hsimp.1 z (hdst_y.symm.trans (hwt.trans hdst_z.symm))
          let M₁ := M.addChord y u
          obtain ⟨hg0₁, hsimp₁, ιV₁, _, _, _, hιV₁_adj, _, _, _, _, hsum₁⟩ :=
            M.addChord_properties y u hg0 hsimp hface_yu hy_ne_u hsrc_yu hnadj_yu
              (k₁ := 2) (by omega) (by rw [hy_face]; omega) hyu_pow
          have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot 3 + facePot (L - 1) := by
            have h := hsum₁ facePot
            rw [hy_face] at h
            change mapPot M₁ + facePot L = mapPot M + facePot 3 + facePot (L - 2 + 1) at h
            rw [show L - 2 + 1 = L - 1 by omega] at h
            exact h
          have hdrop : facePot 3 + facePot (L - 1) < facePot L := by
            rcases hL45 with hL | hL <;> simp [hL, facePot]
          have hV₁ : 3 ≤ M₁.V := by rw [M.addChord_V]; omega
          exact ⟨_, inferInstance, M₁, hg0₁, hsimp₁, hV₁, by omega,
            ιV₁.toEmbedding, fun a b hab => (hιV₁_adj a b).mpr (Or.inl hab)⟩
        · -- Case 3: L ∈ {4, 5}, no distance-2 repeat -> v 0, v 1, v 2, v 3 pairwise distinct!
          push Not at hrep
          let v : ℕ → M.Vert := fun j => M.src ((M.φ ^ j) d₀)
          have hper : (M.φ ^ L) d₀ = d₀ := by
            simpa [L, hd₀_face] using (M.faceLen_eq_min_period d₀).1
          have hne_adj : ∀ j : ℕ, v j ≠ v (j + 1) := by
            intro j
            have hdst : M.dst ((M.φ ^ j) d₀) = v (j + 1) := by
              rw [← M.src_φ ((M.φ ^ j) d₀)]; simp [v, pow_succ', Equiv.Perm.mul_apply]
            rw [← hdst]; exact hsimp.1 _
          have hv01 : v 0 ≠ v 1 := hne_adj 0
          have hv12 : v 1 ≠ v 2 := hne_adj 1
          have hv23 : v 2 ≠ v 3 := hne_adj 2
          have hv02 : v 0 ≠ v 2 := hrep 0 (by omega)
          have hv13 : v 1 ≠ v 3 := hrep 1 (by omega)
          have hv03 : v 0 ≠ v 3 := by
            rcases hL45 with hL | hL
            · have hv4 : v 4 = v 0 := by simp [v, ← hL, hper]
              rw [← hv4]; exact (hne_adj 3).symm
            · have hv5 : v 5 = v 0 := by simp [v, ← hL, hper]
              rw [← hv5]; exact (hrep 3 (by omega)).symm
          -- Step 1: M₁ := M.addLeaf d₀ (leaf vertex w₁, face length L + 2).
          let M₁ := M.addLeaf d₀
          obtain ⟨hg0₁, hsimp₁, ιV₁, ιF₁, hιV₁_src, hιV₁_ne, hιV₁_adj, hw₁_adj,
            hιF₁_face, hφ₁_n, _, hlen₁_ne, hlen₁_eq⟩ := M.addLeaf_properties d₀ hg0 hsimp
          have hLd0 : M.faceLen (M.face d₀) = L := by rw [hd₀_face]
          have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot (L + 2) := by
            simpa [mapPot, hLd0] using addLeaf_sum_faceWeight M d₀ ιF₁ hlen₁_ne hlen₁_eq facePot
          have hlen₁_n : M₁.faceLen (M₁.face none) = L + 2 := by rw [hφ₁_n, hlen₁_eq, hLd0]
          have hpow₁ : ∀ j, j < L → (M₁.φ ^ (j + 1)) none = some (some ((M.φ ^ j) d₀)) :=
            fun j hj => M.addLeaf_φ_pow d₀ j (by omega)
          -- Step 2: M₂ := M₁.addChord none (some (some (M.φ d₀))) (k₁ = 2 -> splits L+2 into 3 and L+1).
          let c₁ : Option (Option D) := some (some ((M.φ ^ 1) d₀))
          have hface₁ : M₁.face none = M₁.face c₁ := by
            rw [hφ₁_n, ← hιF₁_face]
            exact congrArg ιF₁ (toOrbit_pow M.φ 1 d₀).symm
          let M₂ := M₁.addChord none c₁
          obtain ⟨hg0₂, hsimp₂, ιV₂, hιV₂_src, hιV₂_sn, _, hιV₂_adj, _, _, hlen₂B, hpow₂, hsum₂⟩ :=
            M₁.addChord_properties none c₁ hg0₁ hsimp₁ hface₁ (by simp [c₁])
              (by rw [← hιV₁_src]; exact (hιV₁_ne _).symm)
              (by rw [← hιV₁_src, hw₁_adj]; exact hv01.symm)
              (k₁ := 2) (by omega) (by rw [hlen₁_n]; omega) (hpow₁ 1 (by omega))
          have hlen₂_sn : M₂.faceLen (M₂.face (some none)) = L + 1 := by
            rw [hlen₂B, hlen₁_n]; omega
          have hpot₂ : mapPot M₂ + facePot (L + 2) =
              mapPot M₁ + facePot 3 + facePot (L + 1) := by
            have h := hsum₂ facePot
            rw [hlen₁_n] at h
            simpa [mapPot, show L + 2 - 2 + 1 = L + 1 by omega] using h
          -- Step 3: M₃ := M₂.addChord (some none) (some (some (some (some ((M.φ ^ 2) d₀))))) (k₁ = 2 -> 3 and L).
          let c₂ := some (some (some (some ((M.φ ^ 2) d₀))))
          have hpow₂_2 : (M₂.φ ^ 2) (some none) = c₂ := by
            have h := hpow₂ 1 (by rw [hlen₁_n]; omega)
            rw [hpow₁ 2 (by omega)] at h
            exact h
          have hpow₂_3 : (M₂.φ ^ 3) (some none) = some (some (some (some ((M.φ ^ 3) d₀)))) := by
            have h := hpow₂ 2 (by rw [hlen₁_n]; omega)
            rw [hpow₁ 3 (by omega)] at h
            exact h
          have hface₂ : M₂.face (some none) = M₂.face c₂ := by
            rw [← hpow₂_2]; exact (toOrbit_pow M₂.φ 2 (some none)).symm
          have hsrc₂_sn : M₂.src (some none) = ιV₂ (M₁.src none) := hιV₂_sn.symm
          have hsrc₂_c2 : M₂.src c₂ = ιV₂ (ιV₁ (v 2)) := by
            rw [← hιV₂_src, ← hιV₁_src]
          have hnadj₂ : ¬ M₂.graph.Adj (M₂.src (some none)) (M₂.src c₂) := by
            rw [hsrc₂_sn, hsrc₂_c2, hιV₂_adj]
            rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hv02.symm ((hw₁_adj (v 2)).mp hadj)
            · rw [← hιV₁_src] at h2; exact hv12 (ιV₁.injective h2).symm
            · rw [← hιV₁_src] at h1; exact (hιV₁_ne _ h1.symm).elim
          let M₃ := M₂.addChord (some none) c₂
          obtain ⟨hg0₃, hsimp₃, ιV₃, hιV₃_src, hιV₃_sn, _, hιV₃_adj, _, _, hlen₃B, hpow₃, hsum₃⟩ :=
            M₂.addChord_properties (some none) c₂ hg0₂ hsimp₂ hface₂ (by simp [c₂])
              (by rw [hsrc₂_sn, hsrc₂_c2]; intro h; exact (hιV₁_ne _ (ιV₂.injective h).symm).elim)
              hnadj₂ (k₁ := 2) (by omega) (by rw [hlen₂_sn]; omega) hpow₂_2
          have hlen₃_sn : M₃.faceLen (M₃.face (some none)) = L := by
            rw [hlen₃B, hlen₂_sn]; omega
          have hpot₃ : mapPot M₃ + facePot (L + 1) =
              mapPot M₂ + facePot 3 + facePot L := by
            have h := hsum₃ facePot
            rw [hlen₂_sn, show L + 1 - 2 + 1 = L by omega] at h
            exact h
          -- Step 4: M₄ := M₃.addChord (some none) (some^6 ((M.φ ^ 3) d₀)) (k₁ = 2 -> 3 and L-1).
          let c₃ := some (some (some (some (some (some ((M.φ ^ 3) d₀))))))
          have hpow₃_2 : (M₃.φ ^ 2) (some none) = c₃ := by
            have h := hpow₃ 1 (by rw [hlen₂_sn]; omega)
            rw [hpow₂_3] at h
            exact h
          have hface₃ : M₃.face (some none) = M₃.face c₃ := by
            rw [← hpow₃_2]; exact (toOrbit_pow M₃.φ 2 (some none)).symm
          have hsrc₃_sn : M₃.src (some none) = ιV₃ (ιV₂ (M₁.src none)) := by
            rw [← hιV₃_sn, hsrc₂_sn]
          have hsrc₃_c3 : M₃.src c₃ = ιV₃ (ιV₂ (ιV₁ (v 3))) := by
            rw [← hιV₃_src, ← hιV₂_src, ← hιV₁_src]
          have hnadj₃ : ¬ M₃.graph.Adj (M₃.src (some none)) (M₃.src c₃) := by
            rw [hsrc₃_sn, hsrc₃_c3, hιV₃_adj]
            rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
            · rw [hιV₂_adj] at hadj
              rcases hadj with hadj1 | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hv03.symm ((hw₁_adj (v 3)).mp hadj1)
              · rw [← hιV₁_src] at h2; exact hv13 (ιV₁.injective h2).symm
              · rw [← hιV₁_src] at h1; exact (hιV₁_ne _ h1.symm).elim
            · rw [hsrc₂_c2] at h2; exact hv23 (ιV₁.injective (ιV₂.injective h2)).symm
            · rw [hsrc₂_c2] at h1; exact (hιV₁_ne _ (ιV₂.injective h1).symm).elim
          let M₄ := M₃.addChord (some none) c₃
          obtain ⟨hg0₄, hsimp₄, ιV₄, _, _, _, hιV₄_adj, _, _, _, _, hsum₄⟩ :=
            M₃.addChord_properties (some none) c₃ hg0₃ hsimp₃ hface₃ (by simp [c₃])
              (by rw [hsrc₃_sn, hsrc₃_c3]; intro h; exact (hιV₁_ne _ (ιV₂.injective (ιV₃.injective h)).symm).elim)
              hnadj₃ (k₁ := 2) (by omega) (by rw [hlen₃_sn]; omega) hpow₃_2
          have hpot₄ : mapPot M₄ + facePot L =
              mapPot M₃ + facePot 3 + facePot (L - 1) := by
            have h := hsum₄ facePot
            rw [hlen₃_sn] at h
            simpa [mapPot, show L - 2 + 1 = L - 1 by omega] using h
          have hdrop : facePot 3 + facePot 3 + facePot 3 + facePot (L - 1) < facePot L := by
            rcases hL45 with hL | hL <;> simp [hL, facePot]
          have hV₄ : 3 ≤ M₄.V := by
            rw [M₃.addChord_V, M₂.addChord_V, M₁.addChord_V, M.addLeaf_V]; omega
          exact ⟨_, inferInstance, M₄, hg0₄, hsimp₄, hV₄, by omega,
            ((ιV₁.trans ιV₂.toEmbedding).trans ιV₃.toEmbedding).trans ιV₄.toEmbedding,
            fun a b hab =>
              (hιV₄_adj _ _).mpr (Or.inl ((hιV₃_adj _ _).mpr (Or.inl
                ((hιV₂_adj _ _).mpr (Or.inl (hιV₁_adj a b hab))))))⟩

end
end Triangulate

-- ============================================================================
-- Section 5: Homology Exactness, Contractible Edge Lemma, and Contraction
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical
open PermCycles

-- Part 5A: Discrete Homology Exactness on Genus-0 Dart Maps (im δ = ker ∂)

section Homology

variable {D : Type} [Fintype D] (M : DartMap D)

omit [Fintype D] in
lemma face_α_eq_face_σ (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [DartMap.φ, M.α_sq]
  rw [← h, M.face_φ]

omit [Fintype D] in
lemma src_σ_pow (k : ℕ) (d : D) : M.src ((M.σ ^ k) d) = M.src d :=
  toOrbit_pow M.σ k d

omit [Fintype D] in
lemma face_φ_pow (k : ℕ) (d : D) : M.face ((M.φ ^ k) d) = M.face d :=
  toOrbit_pow M.φ k d

def C1 : Submodule ℝ (D → ℝ) where
  carrier := {c : D → ℝ | ∀ d, c (M.α d) = - c d}
  add_mem' ha hb d := by simp [ha d, hb d]; ring
  zero_mem' d := by simp
  smul_mem' r _ ha d := by simp [ha d]

def cobdry : (M.Face → ℝ) →ₗ[ℝ] C1 M where
  toFun g := ⟨fun d => g (M.face d) - g (M.face (M.α d)), fun d => by
    simp only [M.α_sq]; ring⟩
  map_add' g₁ g₂ := Subtype.ext (funext fun d => by
    change (g₁ (M.face d) + g₂ (M.face d)) - (g₁ (M.face (M.α d)) + g₂ (M.face (M.α d))) =
      (g₁ (M.face d) - g₁ (M.face (M.α d))) + (g₂ (M.face d) - g₂ (M.face (M.α d)))
    ring)
  map_smul' r g := Subtype.ext (funext fun d => by
    change r * g (M.face d) - r * g (M.face (M.α d)) =
      r * (g (M.face d) - g (M.face (M.α d)))
    ring)

def bdry : C1 M →ₗ[ℝ] (M.Vert → ℝ) where
  toFun c v := ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c.1 d
  map_add' c₁ c₂ := by ext v; exact Finset.sum_add_distrib
  map_smul' r c := by ext v; exact (Finset.mul_sum _ _ _).symm

lemma bdry_cobdry (g : M.Face → ℝ) : bdry M (cobdry M g) = 0 := by
  ext v
  change ∑ d ∈ Finset.univ.filter (fun d => M.src d = v),
      (g (M.face d) - g (M.face (M.α d))) = 0
  have hrew : ∀ d : D, g (M.face d) - g (M.face (M.α d)) =
      g (M.face d) - g (M.face (M.σ d)) := fun d => by rw [M.face_α_eq_face_σ d]
  simp_rw [hrew, Finset.sum_sub_distrib]
  have hbij : ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face (M.σ d)) =
      ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face d) := by
    refine Finset.sum_bij (fun d _ => M.σ d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.src_σ]; exact hd
    · intro a _ b _ h; exact M.σ.injective h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨M.σ⁻¹ d, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← M.src_σ (M.σ⁻¹ d)]; simpa using hd
    · intro _ _; rfl
  rw [hbij, sub_self]

lemma finrank_ker_cobdry_le_one (hconn : M.IsConnected) :
    Module.finrank ℝ (LinearMap.ker (cobdry M)) ≤ 1 := by
  obtain ⟨d₀⟩ := hconn.1
  have hconst : ∀ g : M.Face → ℝ, cobdry M g = 0 → ∀ f : M.Face, g f = g (M.face d₀) := by
    intro g hg
    have hα : ∀ x : D, g (M.face (M.α x)) = g (M.face x) := fun x => by
      have hx : g (M.face x) - g (M.face (M.α x)) = 0 :=
        congrArg (fun c : C1 M => c.1 x) hg
      linarith
    have hσ : ∀ x : D, g (M.face (M.σ x)) = g (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ x, hα x]
    have hσ_pow : ∀ (n : ℕ) (x : D), g (M.face ((M.σ ^ n) x)) = g (M.face x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
    have hsrc : ∀ x y : D, M.src x = M.src y → g (M.face x) = g (M.face y) := by
      intro x y hxy
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp ((toOrbit_eq_iff M.σ x y).mp hxy)
      rw [← hk, hσ_pow]
    have hwalk : ∀ {u v : M.Vert}, M.graph.Walk u v →
        ∀ x y : D, M.src x = u → M.src y = v → g (M.face x) = g (M.face y) := by
      intro u v w
      induction w with
      | nil => intro x y hx hy; exact hsrc x y (hx.trans hy.symm)
      | @cons a b c hadj _ ih =>
        intro x y hx hy
        obtain ⟨_, e, hes, het⟩ := hadj
        have h1 : g (M.face x) = g (M.face e) := hsrc x e (hx.trans hes.symm)
        have h2 : g (M.face e) = g (M.face (M.α e)) := (hα e).symm
        have h3 : g (M.face (M.α e)) = g (M.face y) := ih (M.α e) y het hy
        exact h1.trans (h2.trans h3)
    intro f
    induction f using Quotient.ind with
    | _ x =>
      obtain ⟨w⟩ := hconn.2 (M.src x) (M.src d₀)
      exact hwalk w x d₀ rfl rfl
  let eval0 : LinearMap.ker (cobdry M) →ₗ[ℝ] ℝ :=
    { toFun := fun g => g.1 (M.face d₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval0 := by
    intro g₁ g₂ h
    apply Subtype.ext; ext f
    rw [hconst g₁.1 (LinearMap.mem_ker.mp g₁.2) f,
      hconst g₂.1 (LinearMap.mem_ker.mp g₂.2) f]
    exact h
  calc Module.finrank ℝ (LinearMap.ker (cobdry M))
      ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self ℝ

lemma finrank_C1_le_E : Module.finrank ℝ (C1 M) ≤ M.E := by
  let evalOut : C1 M →ₗ[ℝ] (CycleOrbit M.α → ℝ) :=
    { toFun := fun c e => c.1 e.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hα_same : ∀ x y : D, M.α.SameCycle x y → y = x ∨ y = M.α x := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.α x y).mp hxy
    subst hk
    clear hxy
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg M.α h)
      · exact Or.inl (by rw [h, M.α_sq])
  have hinj : Function.Injective evalOut := by
    intro c₁ c₂ h
    ext d
    have hout : c₁.1 (toOrbit M.α d).out = c₂.1 (toOrbit M.α d).out :=
      congrFun h (toOrbit M.α d)
    have hsc : M.α.SameCycle d (toOrbit M.α d).out :=
      (toOrbit_eq_iff M.α d _).mp (Quotient.out_eq (toOrbit M.α d)).symm
    rcases hα_same d _ hsc with h1 | h1
    · rw [h1] at hout; exact hout
    · rw [h1, c₁.2 d, c₂.2 d] at hout; linarith
  have hcardE : Fintype.card (CycleOrbit M.α) = M.E := by
    have hsum : Fintype.card D = ∑ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := toOrbit M.α)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hfiber : ∀ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card = 2 := by
      intro e
      have hset : (Finset.univ.filter fun d : D => toOrbit M.α d = e) = {e.out, M.α e.out} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hd
          have hsc : M.α.SameCycle e.out d :=
            (toOrbit_eq_iff M.α _ d).mp ((Quotient.out_eq e).trans hd.symm)
          exact hα_same e.out d hsc
        · rintro (rfl | rfl)
          · exact Quotient.out_eq e
          · rw [toOrbit_apply]; exact Quotient.out_eq e
      rw [hset, Finset.card_insert_of_notMem (by simp [(M.α_ne e.out).symm]), Finset.card_singleton]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have h2E := M.two_mul_E
    omega
  calc Module.finrank ℝ (C1 M)
      ≤ Module.finrank ℝ (CycleOrbit M.α → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card (CycleOrbit M.α) := by simp
    _ = M.E := hcardE

def elemChain (d : D) : C1 M :=
  ⟨fun x => (if x = d then 1 else 0) - (if x = M.α d then 1 else 0), fun x => by
    have h1 : M.α x = d ↔ x = M.α d :=
      ⟨fun h => by rw [← h, M.α_sq], fun h => by rw [h, M.α_sq]⟩
    have h2 : M.α x = M.α d ↔ x = d := M.α.injective.eq_iff
    simp only [h1, h2]; ring⟩

lemma bdry_elemChain (d : D) (v : M.Vert) :
    bdry M (elemChain M d) v = (if M.src d = v then 1 else 0) - (if M.dst d = v then 1 else 0) := by
  change ∑ x ∈ Finset.univ.filter (fun x => M.src x = v),
      ((if x = d then (1 : ℝ) else 0) - (if x = M.α d then 1 else 0)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DartMap.dst]
  rfl

lemma finrank_range_bdry_ge (hconn : M.IsConnected) :
    M.V - 1 ≤ Module.finrank ℝ (LinearMap.range (bdry M)) := by
  obtain ⟨d₀⟩ := hconn.1
  let v₀ := M.src d₀
  let sumMap : (M.Vert → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ v : M.Vert, f v
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun r f => by simpa using (Finset.mul_sum Finset.univ f r).symm }
  have hex_walk : ∀ {u v : M.Vert}, M.graph.Walk u v → ∃ c : C1 M,
      bdry M c = fun x => (if u = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) := by
    intro u v w
    induction w with
    | nil => exact ⟨0, by ext x; simp⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨_, e, hes, het⟩ := hadj
      obtain ⟨c₁, hc₁⟩ := ih
      refine ⟨elemChain M e + c₁, ?_⟩
      ext x
      rw [map_add, Pi.add_apply, bdry_elemChain, hc₁, hes, het]
      ring
  have hle : LinearMap.ker sumMap ≤ LinearMap.range (bdry M) := by
    intro f hf
    have hsum0 : ∑ v : M.Vert, f v = 0 := LinearMap.mem_ker.mp hf
    have hchoice : ∀ v : M.Vert, ∃ c : C1 M,
        bdry M c = fun x => (if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) :=
      fun v => let ⟨w⟩ := hconn.2 v₀ v; hex_walk w
    choose cs hcs using hchoice
    refine ⟨∑ v : M.Vert, (- f v) • cs v, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcs]
    calc ∑ v : M.Vert, (-f v) * ((if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0))
        = (∑ v : M.Vert, (-f v) * (if v₀ = x then (1 : ℝ) else 0)) -
          (∑ v : M.Vert, (-f v) * (if v = x then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = (-(∑ v : M.Vert, f v)) * (if v₀ = x then (1 : ℝ) else 0) - (-f x) := by
            congr 1
            · rw [← Finset.sum_mul, Finset.sum_neg_distrib]
            · simp
      _ = f x := by rw [hsum0]; ring
  have hsurj : Function.Surjective sumMap := fun r => by
    refine ⟨fun x => if x = v₀ then r else 0, ?_⟩
    change ∑ x : M.Vert, (if x = v₀ then r else 0) = r
    simp
  have hrange_top : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange_top, finrank_top] at hrk
  have hdimV : Module.finrank ℝ (M.Vert → ℝ) = M.V := by
    rw [DartMap.V, numCycles_eq_card]; simp
  have hdimR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hmono : Module.finrank ℝ (LinearMap.ker sumMap) ≤
      Module.finrank ℝ (LinearMap.range (bdry M)) := Submodule.finrank_mono hle
  omega

theorem exists_face_potential (hg0 : M.IsGenusZero)
    (c : D → ℝ) (hanti : ∀ d, c (M.α d) = - c d)
    (hbdry : ∀ v : M.Vert, ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c d = 0) :
    ∃ g : M.Face → ℝ, ∀ d : D, g (M.face d) - g (M.face (M.α d)) = c d := by
  have hle : LinearMap.range (cobdry M) ≤ LinearMap.ker (bdry M) := by
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (bdry_cobdry M g)
  have hrk_cob := LinearMap.finrank_range_add_finrank_ker (cobdry M)
  have hrk_bd := LinearMap.finrank_range_add_finrank_ker (bdry M)
  have hdimF : Module.finrank ℝ (M.Face → ℝ) = M.F := by
    rw [DartMap.F, numCycles_eq_card]; simp
  have hker_cob := finrank_ker_cobdry_le_one M hg0.1
  have hC1 := finrank_C1_le_E M
  have hrange_bd := finrank_range_bdry_ge M hg0.1
  have hV_pos : 1 ≤ M.V := by
    obtain ⟨d₀⟩ := hg0.1.1
    rw [DartMap.V, numCycles_eq_card]
    exact Fintype.card_pos_iff.mpr ⟨M.src d₀⟩
  have heuler := hg0.2
  have hfin_ge : Module.finrank ℝ (LinearMap.ker (bdry M)) ≤
      Module.finrank ℝ (LinearMap.range (cobdry M)) := by omega
  have heq : LinearMap.range (cobdry M) = LinearMap.ker (bdry M) :=
    Submodule.eq_of_le_of_finrank_le hle hfin_ge
  have hmem : (⟨c, hanti⟩ : C1 M) ∈ LinearMap.range (cobdry M) := by
    rw [heq]
    exact LinearMap.mem_ker.mpr (funext hbdry)
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, fun d => congrArg (fun x : C1 M => x.1 d) hg⟩

end Homology

-- Part 5B: Vertex Degrees, Triangulation Star Structure, and Contractible Edge Lemma

section TriangulationStar

variable {D : Type} [Fintype D] (T : DartMap D)

def vertDeg (v : T.Vert) : ℕ :=
  (Finset.univ.filter fun d : D => T.src d = v).card

def incident (v : T.Vert) (f : T.Face) : Prop :=
  ∃ d : D, T.src d = v ∧ T.face d = f

lemma vertDeg_pos (v : T.Vert) : 0 < T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 0 < T.vertDeg (T.src d)
    exact Finset.card_pos.mpr ⟨d, by simp⟩

lemma vertDeg_eq_min_period (d : D) :
    (T.σ ^ T.vertDeg (T.src d)) d = d ∧
    ∀ k : ℕ, 0 < k → k < T.vertDeg (T.src d) → (T.σ ^ k) d ≠ d := by
  obtain ⟨k, hk0, hkeq, hkmin⟩ := exists_minimal_pos_pow T.σ (Equiv.Perm.SameCycle.refl T.σ d)
  have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkeq, ih]
  have hbij : (Finset.univ.filter fun x : D => T.src x = T.src d) =
      (Finset.range k).image (fun i => (T.σ ^ i) d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hsame : T.σ.SameCycle d x := ((toOrbit_eq_iff T.σ x d).mp hx).symm
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
      refine ⟨m % k, Nat.mod_lt m hk0, ?_⟩
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    · rintro ⟨i, _, rfl⟩
      exact toOrbit_pow T.σ i d
  have hinj : Set.InjOn (fun i => (T.σ ^ i) d) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact hij.symm
      exact (hkmin (j - i) (by omega) (by omega)).1 hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact hij
      exact (hkmin (i - j) (by omega) (by omega)).1 hdiff
  have hcard : T.vertDeg (T.src d) = k := by
    dsimp only [vertDeg]
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hcard]
  exact ⟨hkeq, fun j hj0 hjk => (hkmin j hj0 hjk).1⟩

lemma vertDeg_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < T.vertDeg (T.src d)) (hj : j < T.vertDeg (T.src d)) :
    (T.σ ^ i) d = (T.σ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact (T.vertDeg_eq_min_period d).2 (j - i) (by omega) (by omega) hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact (T.vertDeg_eq_min_period d).2 (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma tri_φ_cubed (hT : T.IsTriangulation) (d : D) : T.φ (T.φ (T.φ d)) = d := by
  have h := hT.2.2 d
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

omit [Fintype D] in
lemma tri_φ_sq_σ (hT : T.IsTriangulation) (d : D) : (T.φ ^ 2) (T.σ d) = T.α d := by
  have h1 : T.φ (T.α d) = T.σ d := by simp [DartMap.φ, T.α_sq]
  rw [← h1, ← Equiv.Perm.mul_apply, ← pow_succ]
  exact hT.2.2 (T.α d)

lemma tri_faceLen_eq_three (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) (f : T.Face) :
    T.faceLen f = 3 := by
  have hge := T.faceLen_ge_three hT.1.1 hT.2.1 hV3 f
  induction f using Quotient.ind with
  | _ d =>
    change T.faceLen (T.face d) = 3
    change 3 ≤ T.faceLen (T.face d) at hge
    by_contra hne
    have hgt : 3 < T.faceLen (T.face d) := by omega
    exact (T.faceLen_eq_min_period d).2 3 (by omega) hgt (hT.2.2 d)

lemma tri_face_darts (hT : T.IsTriangulation) (d x : D) (hx : T.face x = T.face d) :
    x = d ∨ x = T.φ d ∨ x = (T.φ ^ 2) d := by
  have hsame : T.φ.SameCycle d x := ((toOrbit_eq_iff T.φ x d).mp hx).symm
  obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.φ hsame
  have hmul : ∀ q : ℕ, (T.φ ^ (3 * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hT.2.2 d, ih]
  have hmod : (T.φ ^ (m % 3)) d = x := by
    rw [← hm]
    conv_rhs => rw [← Nat.div_add_mod m 3, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
  interval_cases h : m % 3
  · left; simpa [h] using hmod.symm
  · right; left; simpa [h] using hmod.symm
  · right; right; simpa [h] using hmod.symm

omit [Fintype D] in
lemma tri_face_verts_ne (hT : T.IsTriangulation) (d : D) :
    T.src d ≠ T.dst d ∧ T.dst d ≠ T.dst (T.φ d) ∧ T.dst (T.φ d) ≠ T.src d := by
  have h1 : T.src d ≠ T.dst d := hT.2.1.1 d
  have h2 : T.src (T.φ d) ≠ T.dst (T.φ d) := hT.2.1.1 (T.φ d)
  rw [T.src_φ] at h2
  have h3 : T.src ((T.φ ^ 2) d) ≠ T.dst ((T.φ ^ 2) d) := hT.2.1.1 ((T.φ ^ 2) d)
  have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by
    rw [← T.src_φ (T.φ d)]; rfl
  have ht2 : T.dst ((T.φ ^ 2) d) = T.src d := by
    rw [← T.src_φ ((T.φ ^ 2) d)]
    have : T.φ ((T.φ ^ 2) d) = d := by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 d
    rw [this]
  rw [hs2, ht2] at h3
  exact ⟨h1, h2, h3⟩

lemma tri_face_ne_α (hT : T.IsTriangulation) (d : D) : T.face d ≠ T.face (T.α d) := by
  intro heq
  rcases tri_face_darts T hT d (T.α d) heq.symm with h | h | h
  · exact T.α_ne d h
  · have hsrc := congrArg T.src h
    rw [T.src_φ] at hsrc
    have hdst := congrArg T.dst h
    have h1 : T.dst (T.α d) = T.src d := by simp [DartMap.dst, T.α_sq]
    rw [h1] at hdst
    exact (tri_face_verts_ne T hT d).2.2 hdst.symm
  · have hsrc := congrArg T.src h
    have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by rw [← T.src_φ (T.φ d)]; rfl
    rw [hs2] at hsrc
    exact (tri_face_verts_ne T hT d).2.1 hsrc

lemma tri_vertDeg_ge_two (hT : T.IsTriangulation) (v : T.Vert) : 2 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 2 ≤ T.vertDeg (T.src d)
    have hpos := T.vertDeg_pos (T.src d)
    by_contra hlt
    have h1 : T.vertDeg (T.src d) = 1 := by omega
    have hσd : T.σ d = d := by simpa [h1] using (T.vertDeg_eq_min_period d).1
    have hα : (T.φ ^ 2) d = T.α d := by simpa [hσd] using tri_φ_sq_σ T hT d
    have hloop : T.src (T.φ d) = T.dst (T.φ d) := by
      rw [T.src_φ, ← T.src_φ (T.φ d)]
      change T.dst d = T.src ((T.φ ^ 2) d)
      rw [hα]; rfl
    exact hT.2.1.1 (T.φ d) hloop

lemma tri_vertDeg_ge_three (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (v : T.Vert) :
    3 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d₀ =>
    change 3 ≤ T.vertDeg (T.src d₀)
    have hge2 := tri_vertDeg_ge_two T hT (T.src d₀)
    by_contra hlt
    have h2 : T.vertDeg (T.src d₀) = 2 := by omega
    let d₁ := T.σ d₀
    have hd1_ne : d₁ ≠ d₀ := (T.vertDeg_eq_min_period d₀).2 1 (by omega) (by omega)
    have hσd1 : T.σ d₁ = d₀ := by
      have h := (T.vertDeg_eq_min_period d₀).1
      rw [h2] at h; simpa [d₁, pow_succ', Equiv.Perm.mul_apply] using h
    let e₀ := T.φ d₀
    let e₁ := T.φ d₁
    have hφ2_d0 : (T.φ ^ 2) d₀ = T.α d₁ := by
      simpa [hσd1] using tri_φ_sq_σ T hT d₁
    have hφ2_d1 : (T.φ ^ 2) d₁ = T.α d₀ := by
      simpa [d₁] using tri_φ_sq_σ T hT d₀
    have he0_eq : e₀ = T.α e₁ := by
      apply hT.2.1.2
      · rw [T.src_φ]
        change T.dst d₀ = T.dst e₁
        rw [← T.src_φ e₁]
        change T.dst d₀ = T.src ((T.φ ^ 2) d₁)
        rw [hφ2_d1]; rfl
      · change T.dst e₀ = T.src (T.α (T.α e₁))
        rw [T.α_sq, T.src_φ, ← T.src_φ e₀]
        change T.src ((T.φ ^ 2) d₀) = T.dst d₁
        rw [hφ2_d0]; rfl
    -- Now the 3 vertices {src d₀, dst d₀, dst d₁} are closed under adjacency!
    have hσ_αd0 : T.σ (T.α d₀) = e₀ := by simp [e₀, DartMap.φ]
    have hσ_e0 : T.σ e₀ = T.α d₀ := by
      rw [he0_eq]; change T.φ e₁ = T.α d₀
      exact hφ2_d1
    have hσ_αd1 : T.σ (T.α d₁) = e₁ := by simp [e₁, DartMap.φ]
    have hσ_e1 : T.σ e₁ = T.α d₁ := by
      have he1_eq : e₁ = T.α e₀ := by rw [he0_eq, T.α_sq]
      rw [he1_eq]; change T.φ e₀ = T.α d₁
      exact hφ2_d0
    have horb_2 : ∀ {a b : D}, T.σ a = b → T.σ b = a → ∀ x : D, T.src x = T.src a → x = a ∨ x = b := by
      intro a b hab hba x hx
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ ((toOrbit_eq_iff T.σ x a).mp hx).symm
      have hpow : ∀ n : ℕ, (T.σ ^ n) a = a ∨ (T.σ ^ n) a = b := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · exact Or.inr (by rw [h, hab])
          · exact Or.inl (by rw [h, hba])
      rw [← hm]; exact hpow m
    have hclosed : ∀ {a b : T.Vert}, T.graph.Walk a b →
        (a = T.src d₀ ∨ a = T.dst d₀ ∨ a = T.dst d₁) →
        (b = T.src d₀ ∨ b = T.dst d₀ ∨ b = T.dst d₁) := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons u z _ hadj _ ih =>
        intro hu; apply ih
        obtain ⟨_, x, hxu, hxz⟩ := hadj
        rcases hu with rfl | rfl | rfl
        · rcases horb_2 (rfl : T.σ d₀ = d₁) hσd1 x hxu with rfl | rfl
          · exact Or.inr (Or.inl hxz.symm)
          · exact Or.inr (Or.inr hxz.symm)
        · rcases horb_2 hσ_αd0 hσ_e0 x hxu with rfl | rfl
          · exact Or.inl (by simpa [DartMap.dst, T.α_sq] using hxz.symm)
          · right; right
            rw [← hxz, ← T.src_φ e₀]
            change T.src ((T.φ ^ 2) d₀) = T.dst d₁
            rw [hφ2_d0]; rfl
        · rcases horb_2 hσ_αd1 hσ_e1 x hxu with rfl | rfl
          · left
            rw [← hxz]; change T.src (T.α (T.α d₁)) = T.src d₀
            rw [T.α_sq]; exact T.src_σ d₀
          · right; left
            rw [← hxz, ← T.src_φ e₁]
            change T.src ((T.φ ^ 2) d₁) = T.dst d₀
            rw [hφ2_d1]; rfl
    have hall : ∀ u : T.Vert, u = T.src d₀ ∨ u = T.dst d₀ ∨ u = T.dst d₁ := fun u =>
      let ⟨w⟩ := hT.1.1.2 (T.src d₀) u; hclosed w (Or.inl rfl)
    have hV3 : T.V ≤ 3 := by
      rw [DartMap.V, numCycles_eq_card]
      have hsub : (Finset.univ : Finset T.Vert) ⊆ {T.src d₀, T.dst d₀, T.dst d₁} := by
        intro u _; simp [hall u]
      have hle := Finset.card_le_card hsub
      have hle3 : ({T.src d₀, T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by
          have : ({T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 2 := Finset.card_le_two
          omega)
      simpa [Vert] using hle.trans hle3
    omega

-- Star of v₀ = T.src d₀: basic properties of d_r = (T.σ ^ r) d₀, w_r = T.dst d_r, h_r = T.face d_r.

end TriangulationStar
end
end DartMap

end FaryProof


-- ===== part R1 =====

/-! ## Circle packing, part R1: the angle of a triangle of three tangent circles -/

namespace CirclePack
open Real

/-- angle at the center of the circle of radius `a` in the triangle of centers of three
mutually tangent circles of radii `a, b, c` -/
noncomputable def ang (a b c : ℝ) : ℝ := Real.arccos (1 - 2 * b * c / ((a + b) * (a + c)))

/-- `sqrt (a b c (a+b+c))` -/
noncomputable def kk (a b c : ℝ) : ℝ := Real.sqrt (a * b * c * (a + b + c))

/-- inradius of the triangle of centers -/
noncomputable def wt (a b c : ℝ) : ℝ := kk a b c / (a + b + c)

lemma kk_perm (a b c : ℝ) : kk b c a = kk a b c := by
  unfold kk; congr 1; ring

lemma kk_swap (a b c : ℝ) : kk a c b = kk a b c := by
  unfold kk; congr 1; ring

lemma wt_perm (a b c : ℝ) : wt b c a = wt a b c := by
  unfold wt; rw [kk_perm]; congr 1; ring

lemma kk_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    kk a b c ^ 2 = a * b * c * (a + b + c) := Real.sq_sqrt (by positivity)

lemma kk_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < kk a b c :=
  Real.sqrt_pos.2 (by positivity)

lemma ang_swap (a b c : ℝ) : ang a c b = ang a b c := by
  unfold ang; congr 1; ring

lemma cosArg_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    -1 < 1 - 2 * b * c / ((a + b) * (a + c)) ∧ 1 - 2 * b * c / ((a + b) * (a + c)) < 1 := by
  have hpq : 0 < (a + b) * (a + c) := by positivity
  have h1 : 2 * b * c / ((a + b) * (a + c)) < 2 := by
    rw [div_lt_iff₀ hpq]; nlinarith [mul_pos ha hb, mul_pos ha hc, mul_pos ha ha]
  have h2 : 0 < 2 * b * c / ((a + b) * (a + c)) := by positivity
  constructor <;> linarith

lemma ang_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < ang a b c :=
  Real.arccos_pos.2 (cosArg_bounds ha hb hc).2

lemma ang_lt_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ang a b c < π :=
  Real.arccos_lt_pi.2 (cosArg_bounds ha hb hc).1

lemma cos_ang {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.cos (ang a b c) = 1 - 2 * b * c / ((a + b) * (a + c)) :=
  Real.cos_arccos (cosArg_bounds ha hb hc).1.le (cosArg_bounds ha hb hc).2.le

lemma one_sub_sq_cosArg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 - (1 - 2 * b * c / ((a + b) * (a + c))) ^ 2
      = (2 / ((a + b) * (a + c))) ^ 2 * (a * b * c * (a + b + c)) := by
  have h1 : a + b ≠ 0 := by positivity
  have h2 : a + c ≠ 0 := by positivity
  field_simp
  ring

lemma sqrt_one_sub_sq_cosArg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (1 - (1 - 2 * b * c / ((a + b) * (a + c))) ^ 2)
      = 2 * kk a b c / ((a + b) * (a + c)) := by
  rw [one_sub_sq_cosArg ha hb hc, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  unfold kk; ring

lemma sin_ang {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sin (ang a b c) = 2 * kk a b c / ((a + b) * (a + c)) := by
  unfold ang; rw [Real.sin_arccos, sqrt_one_sub_sq_cosArg ha hb hc]

/-- the three angles of the triangle of centers sum to `π` -/
theorem ang_sum {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ang a b c + ang b c a + ang c a b = π := by
  set α := ang a b c with hα
  set β := ang b c a with hβ
  set γ := ang c a b with hγ
  have hca := cos_ang ha hb hc
  have hsa := sin_ang ha hb hc
  have hcb := cos_ang hb hc ha
  have hsb := sin_ang hb hc ha
  have hcg := cos_ang hc ha hb
  have hsg := sin_ang hc ha hb
  rw [kk_perm] at hsb
  rw [show kk c a b = kk a b c by rw [kk_perm, kk_perm]] at hsg
  have hK := kk_sq ha hb hc
  have hab : a + b ≠ 0 := by positivity
  have hac : a + c ≠ 0 := by positivity
  have hbc : b + c ≠ 0 := by positivity
  have hsin : Real.sin (α + β) = Real.sin γ := by
    rw [Real.sin_add, hsa, hca, hsb, hcb, hsg]
    field_simp
    ring
  have hss : Real.sin α * Real.sin β =
      4 * (a * b * c * (a + b + c)) / (((a + b) * (a + c)) * ((b + c) * (b + a))) := by
    rw [hsa, hsb, div_mul_div_comm, show 2 * kk a b c * (2 * kk a b c) = 4 * kk a b c ^ 2 by ring,
      hK]
  have hcos : Real.cos (α + β) = - Real.cos γ := by
    rw [Real.cos_add, hss, hca, hcb, hcg]
    field_simp
    ring
  have hα0 := ang_pos ha hb hc
  have hβ0 := ang_pos hb hc ha
  have hγ0 := ang_pos hc ha hb
  have hαπ := ang_lt_pi ha hb hc
  have hβπ := ang_lt_pi hb hc ha
  have hγπ := ang_lt_pi hc ha hb
  have hsg0 : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  have hlt : α + β < π := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ Real.sin (α + β - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith
  have heq : α + β = π - γ := by
    apply Real.injOn_cos ⟨by linarith, hlt.le⟩ ⟨by linarith, by linarith⟩
    rw [hcos, Real.cos_pi_sub]
  linarith

/-- the angle is small when the circle is much larger than one neighbour -/
lemma ang_le_sqrt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ang a b c ≤ π * Real.sqrt (c / a) := by
  set t := ang a b c with ht
  have ht0 : 0 ≤ t := (ang_pos ha hb hc).le
  have htπ : t ≤ π := (ang_lt_pi ha hb hc).le
  have hcos := cos_ang ha hb hc
  -- 1 - cos t ≤ 2 c / a
  have hpq : 0 < (a + b) * (a + c) := by positivity
  have h1 : 1 - Real.cos t ≤ 2 * (c / a) := by
    rw [hcos, sub_sub_cancel, show 2 * (c / a) = 2 * c / a by ring, div_le_div_iff₀ hpq ha]
    nlinarith [mul_pos hb hc, mul_pos ha hb, mul_pos ha hc, mul_pos (mul_pos ha hc) hc]
  -- 1 - cos t = 2 sin^2 (t/2) ≥ 2 (t/π)^2
  have h2 : 2 * (t / π) ^ 2 ≤ 1 - Real.cos t := by
    have hs : 2 / π * (t / 2) ≤ Real.sin (t / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hc2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      rw [this, Real.cos_sq']; ring
    have he : 2 / π * (t / 2) = t / π := by field_simp
    rw [he] at hs
    have hnn : 0 ≤ t / π := by positivity
    have := pow_le_pow_left₀ hnn hs 2
    rw [hc2]; linarith
  have h3 : t ^ 2 ≤ (π * Real.sqrt (c / a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hπ : 0 < π := Real.pi_pos
    have h4 : 2 * (t / π) ^ 2 ≤ 2 * (c / a) := le_trans h2 h1
    have h5 : (t / π) ^ 2 ≤ c / a := by linarith
    rw [div_pow, div_le_iff₀ (by positivity)] at h5
    linarith
  have hr : 0 ≤ π * Real.sqrt (c / a) := by positivity
  nlinarith [sq_nonneg (t - π * Real.sqrt (c / a)), sq_nonneg (t + π * Real.sqrt (c / a))]

/-- angle as a function of log radii -/
noncomputable def angL (x y z : ℝ) : ℝ := ang (Real.exp x) (Real.exp y) (Real.exp z)

lemma angL_pos (x y z : ℝ) : 0 < angL x y z := ang_pos (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

lemma angL_lt_pi (x y z : ℝ) : angL x y z < π :=
  ang_lt_pi (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

lemma angL_sum (x y z : ℝ) : angL x y z + angL y z x + angL z x y = π :=
  ang_sum (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

lemma angL_swap (x y z : ℝ) : angL x z y = angL x y z := ang_swap _ _ _

/-- `(x - z) * angle ≤ π` when the neighbour `z` is the smaller one -/
lemma sub_mul_angL_le {x y z : ℝ} (hz : z ≤ x) : (x - z) * angL x y z ≤ π := by
  have h := ang_le_sqrt (Real.exp_pos x) (Real.exp_pos y) (Real.exp_pos z)
  have hexp : Real.sqrt (Real.exp z / Real.exp x) = Real.exp (-((x - z) / 2)) := by
    have : Real.exp z / Real.exp x = Real.exp (-((x - z) / 2)) ^ 2 := by
      rw [← Real.exp_sub, sq, ← Real.exp_add]; ring_nf
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp] at h
  set u := x - z with hu
  have hu0 : 0 ≤ u := by linarith
  have hkey : u * Real.exp (-(u / 2)) ≤ 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 2 by linarith)
    have hpos := Real.exp_pos (u / 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
    nlinarith [sq_nonneg (u / 2 - 1)]
  have hA : 0 ≤ angL x y z := (angL_pos x y z).le
  calc u * angL x y z ≤ u * (π * Real.exp (-(u / 2))) := mul_le_mul_of_nonneg_left h hu0
    _ = π * (u * Real.exp (-(u / 2))) := by ring
    _ ≤ π * 1 := mul_le_mul_of_nonneg_left hkey Real.pi_pos.le
    _ = π := mul_one π

/-- per-face estimate: `x A + y B + z C ≤ π min + 3π` -/
lemma face_weighted_le (x y z : ℝ) :
    x * angL x y z + y * angL y z x + z * angL z x y ≤ π * min x (min y z) + 3 * π := by
  set m := min x (min y z) with hm
  have hmx : m ≤ x := min_le_left _ _
  have hmy : m ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmz : m ≤ z := le_trans (min_le_right _ _) (min_le_right _ _)
  have hcase : m = x ∨ m = y ∨ m = z := by
    rcases le_total x (min y z) with h | h
    · left; exact min_eq_left h
    · rcases le_total y z with h' | h'
      · right; left; rw [hm, min_eq_right h, min_eq_left h']
      · right; right; rw [hm, min_eq_right h, min_eq_right h']
  have hsum := angL_sum x y z
  have hA := (angL_pos x y z).le
  have hB := (angL_pos y z x).le
  have hC := (angL_pos z x y).le
  -- each term (v - m) * angle ≤ π
  have tx : (x - m) * angL x y z ≤ π := by
    rcases hcase with h | h | h
    · rw [h, sub_self, zero_mul]; exact Real.pi_pos.le
    · rw [h, ← angL_swap]; exact sub_mul_angL_le (h ▸ hmx)
    · rw [h]; exact sub_mul_angL_le (h ▸ hmx)
  have ty : (y - m) * angL y z x ≤ π := by
    rcases hcase with h | h | h
    · rw [h]; exact sub_mul_angL_le (h ▸ hmy)
    · rw [h, sub_self, zero_mul]; exact Real.pi_pos.le
    · rw [h, ← angL_swap]; exact sub_mul_angL_le (h ▸ hmy)
  have tz : (z - m) * angL z x y ≤ π := by
    rcases hcase with h | h | h
    · rw [h, ← angL_swap]; exact sub_mul_angL_le (h ▸ hmz)
    · rw [h]; exact sub_mul_angL_le (h ▸ hmz)
    · rw [h, sub_self, zero_mul]; exact Real.pi_pos.le
  have hid : x * angL x y z + y * angL y z x + z * angL z x y =
      m * (angL x y z + angL y z x + angL z x y) + (x - m) * angL x y z + (y - m) * angL y z x +
        (z - m) * angL z x y := by ring
  rw [hid, hsum]
  linarith

end CirclePack


-- ===== part R1b =====

/-! ## Circle packing, part R1b: derivative of the angle along a line in log radii -/

namespace CirclePack
open Real

lemma hasDerivAt_expLine (x p : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (x + s * p)) (Real.exp x * p) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s * p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).const_add x
  simpa using h1.exp

/-- the algebraic core of the derivative formula -/
lemma deriv_core {A B C p q t kk : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hK : kk ^ 2 = A * B * C * (A + B + C)) (hKp : 0 < kk) :
    -(1 / (2 * kk / ((A + B) * (A + C)))) *
      (-(((2 * (B * q) * C + 2 * B * (C * t)) * ((A + B) * (A + C)) -
        2 * B * C * ((A * p + B * q) * (A + C) + (A + B) * (A * p + C * t))) /
          ((A + B) * (A + C)) ^ 2))
      = kk / (A + B + C) * ((q - p) / (A + B) + (t - p) / (A + C)) := by
  have hab : A + B ≠ 0 := by positivity
  have hac : A + C ≠ 0 := by positivity
  have hS : A + B + C ≠ 0 := by positivity
  have hk0 : kk ≠ 0 := hKp.ne'
  have e2 : kk / (A + B + C) * (2 * kk) = 2 * A * B * C := by
    field_simp
    linear_combination hK
  set X := (q - p) / (A + B) + (t - p) / (A + C) with hX
  have hid : ((2 * (B * q) * C + 2 * B * (C * t)) * ((A + B) * (A + C)) -
        2 * B * C * ((A * p + B * q) * (A + C) + (A + B) * (A * p + C * t))) /
          ((A + B) * (A + C)) ^ 2 * ((A + B) * (A + C)) = 2 * A * B * C * X := by
    rw [hX]; field_simp; ring
  have lhs : -(1 / (2 * kk / ((A + B) * (A + C)))) *
      (-(((2 * (B * q) * C + 2 * B * (C * t)) * ((A + B) * (A + C)) -
        2 * B * C * ((A * p + B * q) * (A + C) + (A + B) * (A * p + C * t))) /
          ((A + B) * (A + C)) ^ 2)) = 2 * A * B * C * X / (2 * kk) := by
    rw [← hid]; field_simp
  rw [lhs, ← e2]
  field_simp

/-- `d/ds` of the angle at `s = 0` when the log radii move along `(p, q, t)` -/
theorem hasDerivAt_angLine (x y z p q t : ℝ) :
    HasDerivAt (fun s : ℝ => angL (x + s * p) (y + s * q) (z + s * t))
      (wt (Real.exp x) (Real.exp y) (Real.exp z) *
        ((q - p) / (Real.exp x + Real.exp y) + (t - p) / (Real.exp x + Real.exp z))) 0 := by
  have hA := hasDerivAt_expLine x p
  have hB := hasDerivAt_expLine y q
  have hC := hasDerivAt_expLine z t
  have hA0 := Real.exp_pos x
  have hB0 := Real.exp_pos y
  have hC0 := Real.exp_pos z
  have hnum : HasDerivAt (fun s : ℝ => 2 * Real.exp (y + s * q) * Real.exp (z + s * t))
      (2 * (Real.exp y * q) * Real.exp z + 2 * Real.exp y * (Real.exp z * t)) 0 := by
    have h := (hB.const_mul 2).mul hC
    simp only [zero_mul, add_zero] at h
    exact h
  have hden : HasDerivAt (fun s : ℝ => (Real.exp (x + s * p) + Real.exp (y + s * q)) *
      (Real.exp (x + s * p) + Real.exp (z + s * t)))
      ((Real.exp x * p + Real.exp y * q) * (Real.exp x + Real.exp z) +
        (Real.exp x + Real.exp y) * (Real.exp x * p + Real.exp z * t)) 0 := by
    have h := (hA.add hB).mul (hA.add hC)
    simp only [Pi.add_apply, zero_mul, add_zero] at h
    exact h
  have hden0 : (Real.exp x + Real.exp y) * (Real.exp x + Real.exp z) ≠ 0 := by positivity
  have hquot := hnum.div hden (by simpa using hden0)
  simp only [zero_mul, add_zero] at hquot
  have hg := hquot.const_sub 1
  have hb := cosArg_bounds hA0 hB0 hC0
  have hpt : (1 - 2 * Real.exp (y + 0 * q) * Real.exp (z + 0 * t) /
      ((Real.exp (x + 0 * p) + Real.exp (y + 0 * q)) * (Real.exp (x + 0 * p) + Real.exp (z + 0 * t))))
      = 1 - 2 * Real.exp y * Real.exp z / ((Real.exp x + Real.exp y) * (Real.exp x + Real.exp z)) := by
    simp only [zero_mul, add_zero]
  have harc := Real.hasDerivAt_arccos (x := 1 - 2 * Real.exp (y + 0 * q) * Real.exp (z + 0 * t) /
      ((Real.exp (x + 0 * p) + Real.exp (y + 0 * q)) * (Real.exp (x + 0 * p) + Real.exp (z + 0 * t))))
    (by rw [hpt]; exact ne_of_gt hb.1) (by rw [hpt]; exact ne_of_lt hb.2)
  have hcomp := harc.comp 0 hg
  rw [hpt, sqrt_one_sub_sq_cosArg hA0 hB0 hC0] at hcomp
  have hval := deriv_core (p := p) (q := q) (t := t) hA0 hB0 hC0 (kk_sq hA0 hB0 hC0)
    (kk_pos hA0 hB0 hC0)
  rw [hval] at hcomp
  exact hcomp

end CirclePack


-- ===== part R2a =====

/-! ## Circle packing, part R2a: corner sums, the weighted estimate and level peeling -/

namespace CirclePack
open Real Finset

section Abstract
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable (N : C ≃ C) (vx : C → V)

/-- the angle at corner `c` for log radii `x` -/
noncomputable def cang (x : V → ℝ) (c : C) : ℝ :=
  angL (x (vx c)) (x (vx (N c))) (x (vx (N (N c))))

/-- angle sum at the vertex `v` -/
noncomputable def asum (x : V → ℝ) (v : V) : ℝ :=
  ∑ c ∈ univ.filter (fun c => vx c = v), cang N vx x c

/-- minimum of the log radii over the face of the corner `c` -/
noncomputable def cmin (x : V → ℝ) (c : C) : ℝ :=
  min (x (vx c)) (min (x (vx (N c))) (x (vx (N (N c)))))

variable {N vx}

lemma cang_N (hN : ∀ c, N (N (N c)) = c) (x : V → ℝ) (c : C) :
    cang N vx x (N c) = angL (x (vx (N c))) (x (vx (N (N c)))) (x (vx c)) := by
  unfold cang; rw [hN]

lemma cang_NN (hN : ∀ c, N (N (N c)) = c) (x : V → ℝ) (c : C) :
    cang N vx x (N (N c)) = angL (x (vx (N (N c)))) (x (vx c)) (x (vx (N c))) := by
  unfold cang; rw [hN]

lemma corner_sum (hN : ∀ c, N (N (N c)) = c) (x : V → ℝ) (c : C) :
    cang N vx x c + cang N vx x (N c) + cang N vx x (N (N c)) = π := by
  rw [cang_N hN, cang_NN hN]; exact angL_sum _ _ _

lemma sum_fiber_mul (f : V → ℝ) (g : C → ℝ) :
    ∑ v, f v * ∑ c ∈ univ.filter (fun c => vx c = v), g c = ∑ c, f (vx c) * g c := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise univ vx (fun c => f (vx c) * g c)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]

lemma sum_comp_N (g : C → ℝ) : ∑ c, g (N c) = ∑ c, g c :=
  Equiv.sum_comp N g

/-- `Σ_c x(c) θ_c ≤ (π/3) Σ_c min_c + π |C|` -/
theorem weighted_le (hN : ∀ c, N (N (N c)) = c) (x : V → ℝ) :
    ∑ c, x (vx c) * cang N vx x c ≤ π / 3 * ∑ c, cmin N vx x c + π * Fintype.card C := by
  set S := ∑ c, x (vx c) * cang N vx x c with hS
  have h1 : S = ∑ c, x (vx (N c)) * cang N vx x (N c) :=
    (sum_comp_N (N := N) (fun c => x (vx c) * cang N vx x c)).symm
  have h2 : S = ∑ c, x (vx (N (N c))) * cang N vx x (N (N c)) := by
    rw [h1]; exact (sum_comp_N (N := N) (fun c => x (vx (N c)) * cang N vx x (N c))).symm
  have h3 : 3 * S ≤ ∑ c, (π * cmin N vx x c + 3 * π) := by
    have : 3 * S = ∑ c, (x (vx c) * cang N vx x c + x (vx (N c)) * cang N vx x (N c) +
        x (vx (N (N c))) * cang N vx x (N (N c))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2]; ring
    rw [this]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [cang_N hN, cang_NN hN]
    unfold cang cmin
    exact face_weighted_le _ _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h3
  linarith

/-- the peeling functional -/
noncomputable def hfun (B : Finset V) (x : V → ℝ) : ℝ :=
  6 * ∑ v ∈ univ.filter (fun v => v ∉ B), x v - ∑ c, cmin N vx x c

lemma min3_min (a b c t : ℝ) :
    min (min a t) (min (min b t) (min c t)) = min (min a (min b c)) t := by
  simp only [min_def]; split_ifs <;> linarith

lemma max3_max (a b c t : ℝ) :
    min (max a t) (min (max b t) (max c t)) = max (min a (min b c)) t := by
  simp only [min_def, max_def]; split_ifs <;> linarith

end Abstract
end CirclePack


-- ===== part R2b =====

/-! ## Circle packing, part R2b: peeling of levels -/

namespace CirclePack
open Real Finset

section Abstract
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {N : C ≃ C} {vx : C → V}

lemma cmin_le (x : V → ℝ) (c : C) : cmin N vx x c ≤ x (vx c) := min_le_left _ _

lemma cmin_mem (x : V → ℝ) (c : C) :
    cmin N vx x c = x (vx c) ∨ cmin N vx x c = x (vx (N c)) ∨ cmin N vx x c = x (vx (N (N c))) := by
  unfold cmin
  rcases le_total (x (vx c)) (min (x (vx (N c))) (x (vx (N (N c))))) with h | h
  · left; exact min_eq_left h
  · rcases le_total (x (vx (N c))) (x (vx (N (N c)))) with h' | h'
    · right; left; rw [min_eq_right h, min_eq_left h']
    · right; right; rw [min_eq_right h, min_eq_right h']

lemma cmin_comp_min (x : V → ℝ) (t : ℝ) (c : C) :
    cmin N vx (fun v => min (x v) t) c = min (cmin N vx x c) t := by
  unfold cmin; exact min3_min _ _ _ _

lemma cmin_comp_max (x : V → ℝ) (t : ℝ) (c : C) :
    cmin N vx (fun v => max (x v) t) c = max (cmin N vx x c) t := by
  unfold cmin; exact max3_max _ _ _ _

/-- level peeling: `3 (x u - x w) ≤ hfun x` -/
theorem peel (B : Finset V) (hB : B.Nonempty)
    (hup : ∀ U : Finset V, U.Nonempty → Disjoint U B →
      (univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card + 3 ≤ 6 * U.card)
    (hlow : ∀ L : Finset V, L.Nonempty → Disjoint L B →
      6 * L.card + 3 ≤ (univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card) :
    ∀ x : V → ℝ, (∀ v ∈ B, x v = 0) → ∀ u w, 3 * (x u - x w) ≤ hfun (N := N) (vx := vx) B x := by
  obtain ⟨b0, hb0⟩ := hB
  have hne : (univ : Finset V).Nonempty := ⟨b0, mem_univ _⟩
  -- strong induction on the number of values
  suffices H : ∀ n : ℕ, ∀ x : V → ℝ, (univ.image x).card = n → (∀ v ∈ B, x v = 0) →
      ∀ u w, 3 * (x u - x w) ≤ hfun (N := N) (vx := vx) B x from fun x hx u w => H _ x rfl hx u w
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hcard hx0 u w
  by_cases hpos : ∃ v, 0 < x v
  · -- lower the top level
    obtain ⟨vM, -, hvM⟩ := exists_mem_eq_sup' hne x
    have hxM : ∀ v, x v ≤ x vM := fun v => hvM ▸ le_sup' x (mem_univ v)
    set M := x vM with hM
    have hMpos : 0 < M := by obtain ⟨v, hv⟩ := hpos; exact lt_of_lt_of_le hv (hxM v)
    set Lo := univ.filter (fun v => x v < M) with hLo
    have hb0Lo : b0 ∈ Lo := by simp [hLo, hx0 b0 hb0, hMpos]
    have hLone : Lo.Nonempty := ⟨b0, hb0Lo⟩
    obtain ⟨v', hv'Lo, hv'⟩ := exists_mem_eq_sup' hLone x
    have hsup : ∀ v ∈ Lo, x v ≤ x v' := fun v hv => hv' ▸ le_sup' x hv
    set M' := x v' with hM'
    have hM'lt : M' < M := (mem_filter.1 hv'Lo).2
    have hdich : ∀ v, x v = M ∨ x v ≤ M' := by
      intro v
      rcases eq_or_lt_of_le (hxM v) with h | h
      · left; exact h
      · right; exact hsup v (mem_filter.2 ⟨mem_univ v, h⟩)
    have h0M' : 0 ≤ M' := by
      have := hsup b0 hb0Lo
      rw [hx0 b0 hb0] at this; exact this
    set x' : V → ℝ := fun v => min (x v) M' with hx'
    have hx'0 : ∀ v ∈ B, x' v = 0 := by
      intro v hv; simp only [hx', hx0 v hv]; exact min_eq_left h0M'
    -- fewer values
    have himg : univ.image x' ⊆ (univ.image x).erase M := by
      intro y hy
      obtain ⟨v, -, rfl⟩ := mem_image.1 hy
      rcases hdich v with h | h
      · simp only [hx', h, min_eq_right hM'lt.le]
        exact mem_erase.2 ⟨hM'lt.ne, mem_image.2 ⟨v', mem_univ _, rfl⟩⟩
      · simp only [hx', min_eq_left h]
        exact mem_erase.2 ⟨by linarith [hM'lt], mem_image.2 ⟨v, mem_univ _, rfl⟩⟩
    have hlt : (univ.image x').card < n := by
      rw [← hcard]
      calc (univ.image x').card ≤ ((univ.image x).erase M).card := card_le_card himg
        _ < (univ.image x).card := card_erase_lt_of_mem (mem_image.2 ⟨vM, mem_univ _, rfl⟩)
    have hIH := ih _ hlt x' rfl hx'0 v' w
    -- the top set
    set U := univ.filter (fun v => x v = M) with hU
    have hUne : U.Nonempty := ⟨vM, by simp [hU, hM]⟩
    have hUB : Disjoint U B := by
      rw [Finset.disjoint_left]
      intro v hvU hvB
      have h1 := (mem_filter.1 hvU).2
      rw [hx0 v hvB] at h1; linarith
    have hupU := hup U hUne hUB
    -- difference of the functional
    have hdiffV : ∑ v ∈ univ.filter (fun v => v ∉ B), (x v - x' v) = (M - M') * U.card := by
      have : ∀ v ∈ univ.filter (fun v => v ∉ B), x v - x' v = if v ∈ U then M - M' else 0 := by
        intro v _
        rcases hdich v with h | h
        · have hvU : v ∈ U := by simp [hU, h]
          simp only [hx', h, min_eq_right hM'lt.le, if_pos hvU]
        · have hvU : v ∉ U := by simp [hU]; intro h'; rw [h'] at h; linarith
          simp only [hx', min_eq_left h, if_neg hvU, sub_self]
      have hsub : U ⊆ univ.filter (fun v => v ∉ B) := fun v hv =>
        mem_filter.2 ⟨mem_univ _, fun hvB => Finset.disjoint_left.1 hUB hv hvB⟩
      rw [sum_congr rfl this, sum_ite_mem, Finset.inter_eq_right.2 hsub, sum_const, nsmul_eq_mul,
        mul_comm]
    have hdiffC : ∑ c, (cmin N vx x c - cmin N vx x' c) = (M - M') *
        (univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card := by
      have : ∀ c ∈ (univ : Finset C), cmin N vx x c - cmin N vx x' c =
          if (vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U) then M - M' else 0 := by
        intro c _
        rw [hx', cmin_comp_min]
        have hiff : cmin N vx x c = M ↔ (vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U) := by
          simp only [hU, mem_filter, mem_univ, true_and]
          unfold cmin
          constructor
          · intro h
            refine ⟨le_antisymm (hxM _) ?_, le_antisymm (hxM _) ?_, le_antisymm (hxM _) ?_⟩
            · rw [← h]; exact min_le_left _ _
            · rw [← h]; exact le_trans (min_le_right _ _) (min_le_left _ _)
            · rw [← h]; exact le_trans (min_le_right _ _) (min_le_right _ _)
          · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3, min_self, min_self]
        by_cases hc : (vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)
        · rw [if_pos hc, (hiff.2 hc), min_eq_right hM'lt.le]
        · rw [if_neg hc]
          have hcm : cmin N vx x c ≤ M' := by
            rcases cmin_mem (N := N) (vx := vx) x c with h | h | h <;>
            · rcases hdich _ with h' | h'
              · exact absurd (h.trans h') (fun h'' => hc (hiff.1 h''))
              · rw [h]; exact h'
          rw [min_eq_left hcm, sub_self]
      rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        mul_comm]
    have hh : hfun (N := N) (vx := vx) B x - hfun (N := N) (vx := vx) B x' = (M - M') * (6 * (U.card : ℝ) -
        (univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card) := by
      unfold hfun
      have e1 := hdiffV
      have e2 := hdiffC
      rw [sum_sub_distrib] at e1 e2
      linear_combination 6 * e1 - e2
    have hcast : ((univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card : ℝ)
        + 3 ≤ 6 * U.card := by exact_mod_cast hupU
    have hx'v' : x' v' = M' := by simp only [hx', hM', min_self]
    have hx'w : x' w ≤ x w := min_le_left _ _
    have hxu : x u ≤ M := hxM u
    rw [hx'v'] at hIH
    have hMM : 0 ≤ M - M' := by linarith
    have hprod : (M - M') * 3 ≤ (M - M') * (6 * (U.card : ℝ) -
        ((univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [hcast]) hMM
    linarith
  · push Not at hpos
    by_cases hneg : ∃ v, x v < 0
    · -- raise the bottom level
      obtain ⟨vm, -, hvm⟩ := exists_mem_eq_inf' hne x
      have hxm : ∀ v, x vm ≤ x v := fun v => hvm ▸ inf'_le x (mem_univ v)
      set m := x vm with hm
      have hmneg : m < 0 := by obtain ⟨v, hv⟩ := hneg; exact lt_of_le_of_lt (hxm v) hv
      set Up := univ.filter (fun v => m < x v) with hUp
      have hb0Up : b0 ∈ Up := by simp [hUp, hx0 b0 hb0, hmneg]
      have hUpne : Up.Nonempty := ⟨b0, hb0Up⟩
      obtain ⟨v', hv'Up, hv'⟩ := exists_mem_eq_inf' hUpne x
      have hinf : ∀ v ∈ Up, x v' ≤ x v := fun v hv => hv' ▸ inf'_le x hv
      set m' := x v' with hm'
      have hm'gt : m < m' := (mem_filter.1 hv'Up).2
      have hdich : ∀ v, x v = m ∨ m' ≤ x v := by
        intro v
        rcases eq_or_lt_of_le (hxm v) with h | h
        · left; exact h.symm
        · right; exact hinf v (mem_filter.2 ⟨mem_univ v, h⟩)
      have hm'0 : m' ≤ 0 := by
        have := hinf b0 hb0Up
        rw [hx0 b0 hb0] at this; exact this
      set x' : V → ℝ := fun v => max (x v) m' with hx'
      have hx'0 : ∀ v ∈ B, x' v = 0 := by
        intro v hv; simp only [hx', hx0 v hv]; exact max_eq_left hm'0
      have himg : univ.image x' ⊆ (univ.image x).erase m := by
        intro y hy
        obtain ⟨v, -, rfl⟩ := mem_image.1 hy
        rcases hdich v with h | h
        · simp only [hx', h, max_eq_right hm'gt.le]
          exact mem_erase.2 ⟨hm'gt.ne', mem_image.2 ⟨v', mem_univ _, rfl⟩⟩
        · simp only [hx', max_eq_left h]
          exact mem_erase.2 ⟨by linarith [hm'gt], mem_image.2 ⟨v, mem_univ _, rfl⟩⟩
      have hlt : (univ.image x').card < n := by
        rw [← hcard]
        calc (univ.image x').card ≤ ((univ.image x).erase m).card := card_le_card himg
          _ < (univ.image x).card := card_erase_lt_of_mem (mem_image.2 ⟨vm, mem_univ _, rfl⟩)
      have hIH := ih _ hlt x' rfl hx'0 u v'
      set L := univ.filter (fun v => x v = m) with hL
      have hLne : L.Nonempty := ⟨vm, by simp [hL, hm]⟩
      have hLB : Disjoint L B := by
        rw [Finset.disjoint_left]
        intro v hvL hvB
        have h1 := (mem_filter.1 hvL).2
        rw [hx0 v hvB] at h1; linarith
      have hlowL := hlow L hLne hLB
      have hdiffV : ∑ v ∈ univ.filter (fun v => v ∉ B), (x v - x' v) = (m - m') * L.card := by
        have : ∀ v ∈ univ.filter (fun v => v ∉ B), x v - x' v = if v ∈ L then m - m' else 0 := by
          intro v _
          rcases hdich v with h | h
          · have hvL : v ∈ L := by simp [hL, h]
            simp only [hx', h, max_eq_right hm'gt.le, if_pos hvL]
          · have hvL : v ∉ L := by simp [hL]; intro h'; rw [h'] at h; linarith
            simp only [hx', max_eq_left h, if_neg hvL, sub_self]
        have hsub : L ⊆ univ.filter (fun v => v ∉ B) := fun v hv =>
          mem_filter.2 ⟨mem_univ _, fun hvB => Finset.disjoint_left.1 hLB hv hvB⟩
        rw [sum_congr rfl this, sum_ite_mem, Finset.inter_eq_right.2 hsub, sum_const, nsmul_eq_mul,
          mul_comm]
      have hdiffC : ∑ c, (cmin N vx x c - cmin N vx x' c) = (m - m') *
          (univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card := by
        have : ∀ c ∈ (univ : Finset C), cmin N vx x c - cmin N vx x' c =
            if (vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L) then m - m' else 0 := by
          intro c _
          rw [hx', cmin_comp_max]
          have hiff : cmin N vx x c = m ↔ (vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L) := by
            simp only [hL, mem_filter, mem_univ, true_and]
            constructor
            · intro h
              rcases cmin_mem (N := N) (vx := vx) x c with h' | h' | h'
              · left; rw [← h', h]
              · right; left; rw [← h', h]
              · right; right; rw [← h', h]
            · intro h
              apply le_antisymm _ (le_min (hxm _) (le_min (hxm _) (hxm _)))
              rcases h with h | h | h
              · rw [← h]; exact min_le_left _ _
              · rw [← h]; exact le_trans (min_le_right _ _) (min_le_left _ _)
              · rw [← h]; exact le_trans (min_le_right _ _) (min_le_right _ _)
          by_cases hc : (vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)
          · rw [if_pos hc, (hiff.2 hc), max_eq_right hm'gt.le]
          · rw [if_neg hc]
            have hcm : m' ≤ cmin N vx x c := by
              unfold cmin
              refine le_min ?_ (le_min ?_ ?_)
              · rcases hdich (vx c) with h' | h'
                · exact absurd (Or.inl (by simp [hL, h'])) hc
                · exact h'
              · rcases hdich (vx (N c)) with h' | h'
                · exact absurd (Or.inr (Or.inl (by simp [hL, h']))) hc
                · exact h'
              · rcases hdich (vx (N (N c))) with h' | h'
                · exact absurd (Or.inr (Or.inr (by simp [hL, h']))) hc
                · exact h'
            rw [max_eq_left hcm, sub_self]
        rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
          mul_comm]
      have hh : hfun (N := N) (vx := vx) B x - hfun (N := N) (vx := vx) B x' = (m' - m) *
          ((univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card -
            6 * (L.card : ℝ)) := by
        unfold hfun
        have e1 := hdiffV
        have e2 := hdiffC
        rw [sum_sub_distrib] at e1 e2
        linear_combination 6 * e1 - e2
      have hcast : 6 * (L.card : ℝ) + 3 ≤
          ((univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card : ℝ) := by
        exact_mod_cast hlowL
      have hx'v' : x' v' = m' := by simp only [hx', hm', max_self]
      have hx'u : x u ≤ x' u := le_max_left _ _
      have hxw : m ≤ x w := hxm w
      rw [hx'v'] at hIH
      have hmm : 0 ≤ m' - m := by linarith
      have hprod : (m' - m) * 3 ≤ (m' - m) *
          (((univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card : ℝ) -
            6 * (L.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hcast]) hmm
      linarith
    · push Not at hneg
      have hz : ∀ v, x v = 0 := fun v => le_antisymm (hpos v) (hneg v)
      have : hfun (N := N) (vx := vx) B x = 0 := by
        unfold hfun cmin; simp [hz]
      rw [this, hz u, hz w]; norm_num

end Abstract
end CirclePack


-- ===== part R2c =====

/-! ## Circle packing, part R2c: existence of radii with angle sums `2π` (Dirichlet problem) -/

namespace CirclePack
open Real Finset

lemma continuous_angL3 : Continuous (fun p : ℝ × ℝ × ℝ => angL p.1 p.2.1 p.2.2) := by
  unfold angL ang
  refine Real.continuous_arccos.comp (Continuous.sub continuous_const (Continuous.div ?_ ?_ ?_))
  · fun_prop
  · fun_prop
  · intro p; positivity

lemma continuous_angL_comp {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun x => angL (f x) (g x) (h x)) := by
  unfold angL ang
  refine Real.continuous_arccos.comp (continuous_const.sub (Continuous.div ?_ ?_ ?_))
  · fun_prop
  · fun_prop
  · intro x; positivity

lemma deriv_nonneg_of_min {f : ℝ → ℝ} {D ε : ℝ} (hε : 0 < ε) (hf : HasDerivAt f D 0)
    (h : ∀ s ∈ Set.Ioo 0 ε, f 0 ≤ f s) : 0 ≤ D := by
  have ht := hf.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  have hmem : Set.Ioo (0 : ℝ) ε ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT hε
  filter_upwards [hmem] with t ht'
  have h1 := h t ht'
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht'.1.le) (by linarith)

section Abstract
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
variable {N : C ≃ C} {vx : C → V}

lemma continuous_cang (c : C) : Continuous (fun x : V → ℝ => cang N vx x c) := by
  unfold cang
  exact continuous_angL_comp (continuous_apply _) (continuous_apply _) (continuous_apply _)

lemma continuous_asum (v : V) : Continuous (fun x : V → ℝ => asum N vx x v) := by
  unfold asum
  exact continuous_finset_sum _ fun c _ => continuous_cang c

/-- deficiency, set to `0` on the boundary -/
noncomputable def dfn (B : Finset V) (x : V → ℝ) (v : V) : ℝ :=
  if v ∈ B then 0 else 2 * π - asum N vx x v

lemma continuous_dfn (B : Finset V) (v : V) : Continuous (fun x : V → ℝ => dfn (N := N) (vx := vx) B x v) := by
  unfold dfn
  by_cases hv : v ∈ B
  · simp only [hv, if_true]; exact continuous_const
  · simp only [hv, if_false]; exact continuous_const.sub (continuous_asum v)

lemma hasDerivAt_cang_line (x w : V → ℝ) (c : C) :
    HasDerivAt (fun s : ℝ => cang N vx (x + s • w) c)
      (wt (Real.exp (x (vx c))) (Real.exp (x (vx (N c)))) (Real.exp (x (vx (N (N c))))) *
        ((w (vx (N c)) - w (vx c)) / (Real.exp (x (vx c)) + Real.exp (x (vx (N c)))) +
          (w (vx (N (N c))) - w (vx c)) / (Real.exp (x (vx c)) + Real.exp (x (vx (N (N c))))))) 0 := by
  have hfun : (fun s : ℝ => cang N vx (x + s • w) c) = fun s : ℝ =>
      angL (x (vx c) + s * w (vx c)) (x (vx (N c)) + s * w (vx (N c)))
        (x (vx (N (N c))) + s * w (vx (N (N c)))) := by
    funext s; simp [cang, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  exact hasDerivAt_angLine _ _ _ _ _ _

/-- the quadratic form identity behind the descent direction -/
lemma quad_identity (hN : ∀ c, N (N (N c)) = c) (r d : V → ℝ) :
    ∑ c, d (vx c) * (wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) *
        ((d (vx c) - d (vx (N c))) / (r (vx c) + r (vx (N c))) +
          (d (vx c) - d (vx (N (N c)))) / (r (vx c) + r (vx (N (N c))))))
      = ∑ c, wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) / (r (vx c) + r (vx (N c))) *
          (d (vx c) - d (vx (N c))) ^ 2 := by
  set W : C → ℝ := fun c => wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) with hW
  have hWN : ∀ c, W (N c) = W c := by
    intro c; simp only [hW, hN]; exact wt_perm _ _ _
  have h2 : ∑ c, d (vx c) * (W c * ((d (vx c) - d (vx (N (N c)))) / (r (vx c) + r (vx (N (N c))))))
      = ∑ c, d (vx (N c)) * (W c * ((d (vx (N c)) - d (vx c)) / (r (vx (N c)) + r (vx c)))) := by
    rw [← sum_comp_N (N := N) (fun c => d (vx c) * (W c * ((d (vx c) - d (vx (N (N c)))) /
      (r (vx c) + r (vx (N (N c)))))))]
    refine sum_congr rfl fun c _ => ?_
    simp only [hWN, hN]
  have e : ∀ c, d (vx c) * (W c * ((d (vx c) - d (vx (N c))) / (r (vx c) + r (vx (N c))) +
      (d (vx c) - d (vx (N (N c)))) / (r (vx c) + r (vx (N (N c)))))) =
      d (vx c) * (W c * ((d (vx c) - d (vx (N c))) / (r (vx c) + r (vx (N c))))) +
      d (vx c) * (W c * ((d (vx c) - d (vx (N (N c)))) / (r (vx c) + r (vx (N (N c)))))) := by
    intro c; ring
  rw [sum_congr rfl fun c _ => e c, sum_add_distrib, h2, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [add_comm (r (vx (N c))) (r (vx c))]
  ring

/-- existence of log radii, zero on the boundary `B`, with angle sum `2π` at every inner vertex -/
theorem radii_exist (hN : ∀ c, N (N (N c)) = c) (B : Finset V) (hB : B.Nonempty)
    (hup : ∀ U : Finset V, U.Nonempty → Disjoint U B →
      (univ.filter (fun c => vx c ∈ U ∧ vx (N c) ∈ U ∧ vx (N (N c)) ∈ U)).card + 3 ≤ 6 * U.card)
    (hlow : ∀ L : Finset V, L.Nonempty → Disjoint L B →
      6 * L.card + 3 ≤ (univ.filter (fun c => vx c ∈ L ∨ vx (N c) ∈ L ∨ vx (N (N c)) ∈ L)).card)
    (hconn : ∀ g : V → ℝ, (∀ v ∈ B, g v = 0) → (∀ c, g (vx c) = g (vx (N c))) → ∀ v, g v = 0) :
    ∃ x : V → ℝ, (∀ v ∈ B, x v = 0) ∧ ∀ v, v ∉ B → asum N vx x v = 2 * π := by
  obtain ⟨b0, hb0⟩ := hB
  set n : ℝ := (Fintype.card C : ℝ) with hn
  set R : ℝ := Real.sqrt (Fintype.card V) * (n + 1) with hR
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hR0 : 0 ≤ R := by positivity
  set K : Set (V → ℝ) := {x | ∀ v ∈ B, x v = 0} ∩ {x | ∑ v, x v ^ 2 ≤ R ^ 2} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · have : {x : V → ℝ | ∀ v ∈ B, x v = 0} = ⋂ v ∈ B, {x | x v = 0} := by
          ext x; simp
        rw [this]
        exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const
      · exact isClosed_le (continuous_finset_sum _ fun v _ => (continuous_apply v).pow 2)
          continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := R)).subset fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR0]
      intro v
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (x v ^ 2) ≤ Real.sqrt (∑ w, x w ^ 2) :=
            Real.sqrt_le_sqrt (single_le_sum (fun w _ => sq_nonneg (x w)) (mem_univ v))
        _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hx.2
        _ = R := Real.sqrt_sq hR0
  set G : (V → ℝ) → ℝ := fun x => ∑ v, (dfn (N := N) (vx := vx) B x v) ^ 2 / 2 with hG
  have hGc : Continuous G :=
    continuous_finset_sum _ fun v _ => ((continuous_dfn B v).pow 2).div_const 2
  have hK0 : (0 : V → ℝ) ∈ K := ⟨fun v _ => rfl, by simp; positivity⟩
  obtain ⟨xs, hxsK, hmin⟩ := hKc.exists_isMinOn ⟨0, hK0⟩ hGc.continuousOn
  set d : V → ℝ := fun v => dfn (N := N) (vx := vx) B xs v with hd
  have hdB : ∀ v ∈ B, d v = 0 := by intro v hv; simp [hd, dfn, hv]
  suffices hkey : ∀ c, d (vx c) = d (vx (N c)) by
    have h0 := hconn d hdB hkey
    refine ⟨xs, hxsK.1, fun v hv => ?_⟩
    have := h0 v
    simp only [hd, dfn, hv, if_false] at this
    linarith
  by_cases hd0 : ∀ v, d v = 0
  · intro c; rw [hd0, hd0]
  push Not at hd0
  obtain ⟨v1, hv1⟩ := hd0
  set w : V → ℝ := fun v => - d v with hw
  set r : V → ℝ := fun v => Real.exp (xs v) with hr
  have hr0 : ∀ v, 0 < r v := fun v => Real.exp_pos _
  -- derivative of s ↦ G (xs + s w)
  set θ' : C → ℝ := fun c => wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) *
      ((w (vx (N c)) - w (vx c)) / (r (vx c) + r (vx (N c))) +
        (w (vx (N (N c))) - w (vx c)) / (r (vx c) + r (vx (N (N c))))) with hθ'
  set dfn' : V → ℝ := fun v => if v ∈ B then 0 else - ∑ c ∈ univ.filter (fun c => vx c = v), θ' c
    with hdfn'
  have hderv : ∀ v, HasDerivAt (fun s : ℝ => dfn (N := N) (vx := vx) B (xs + s • w) v) (dfn' v) 0 := by
    intro v
    by_cases hv : v ∈ B
    · simp only [dfn, hdfn', hv, if_true]; exact hasDerivAt_const _ _
    · simp only [dfn, hdfn', hv, if_false]
      refine HasDerivAt.const_sub _ ?_
      unfold asum
      exact HasDerivAt.fun_sum (u := univ.filter (fun c => vx c = v))
        (fun c _ => hasDerivAt_cang_line xs w c)
  set f : ℝ → ℝ := fun s => G (xs + s • w) with hf
  set D : ℝ := ∑ v, d v * dfn' v with hD
  have hfd : HasDerivAt f D 0 := by
    show HasDerivAt (fun s : ℝ => ∑ v, (dfn (N := N) (vx := vx) B (xs + s • w) v) ^ 2 / 2) D 0
    have hs := HasDerivAt.fun_sum (u := univ) fun v _ => ((hderv v).fun_pow 2).div_const 2
    refine hs.congr_deriv ?_
    simp only [zero_smul, add_zero, hD, hd]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    ring
  -- D = - Q
  set Q : ℝ := ∑ c, wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) / (r (vx c) + r (vx (N c))) *
      (d (vx c) - d (vx (N c))) ^ 2 with hQ
  have hDQ : D = - Q := by
    have h1 : D = - ∑ v, d v * ∑ c ∈ univ.filter (fun c => vx c = v), θ' c := by
      rw [hD, ← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ B
      · simp [hdfn', hv, hdB v hv]
      · simp [hdfn', hv]
    rw [h1, sum_fiber_mul, hQ, ← quad_identity hN r d]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    simp only [hθ', hw]
    ring
  have hQnn : 0 ≤ Q := by
    refine sum_nonneg fun c _ => mul_nonneg ?_ (sq_nonneg _)
    unfold wt
    have := kk_pos (hr0 (vx c)) (hr0 (vx (N c))) (hr0 (vx (N (N c))))
    have := hr0 (vx c); have := hr0 (vx (N c)); have := hr0 (vx (N (N c)))
    positivity
  -- admissible interval
  set A : ℝ := ∑ v, xs v ^ 2 with hA
  set P : ℝ := ∑ v, xs v * w v with hP
  set Qw : ℝ := ∑ v, w v ^ 2 with hQw
  have hQw : 0 < Qw := by
    have hw1 : w v1 ≠ 0 := by simp only [hw]; exact neg_ne_zero.2 hv1
    have : 0 < w v1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hw1))
    exact lt_of_lt_of_le this (single_le_sum (fun v _ => sq_nonneg (w v)) (mem_univ v1))
  have hAR : A ≤ R ^ 2 := hxsK.2
  have hnorm : ∀ s : ℝ, ∑ v, (xs + s • w) v ^ 2 = A + 2 * s * P + s ^ 2 * Qw := by
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, hP, hQw]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  have hBmem : ∀ s : ℝ, ∀ v ∈ B, (xs + s • w) v = 0 := by
    intro s v hv
    simp [hw, hdB v hv, hxsK.1 v hv]
  have hmemK : ∀ s : ℝ, A + 2 * s * P + s ^ 2 * Qw ≤ R ^ 2 → xs + s • w ∈ K := by
    intro s hs
    refine ⟨fun v hv => hBmem s v hv, ?_⟩
    show ∑ v, (xs + s • w) v ^ 2 ≤ R ^ 2
    rw [hnorm]; exact hs
  have hadm : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo (0 : ℝ) ε, xs + s • w ∈ K := by
    rcases lt_or_eq_of_le hAR with hlt | heq
    · have hden : 0 < 2 * |P| + Qw + 1 := by positivity
      refine ⟨min 1 ((R ^ 2 - A) / (2 * |P| + Qw + 1)), lt_min (by norm_num)
        (div_pos (by linarith) hden), fun s hs => hmemK s ?_⟩
      have hs1 : s ≤ 1 := le_trans hs.2.le (min_le_left _ _)
      have hs2 : s ≤ (R ^ 2 - A) / (2 * |P| + Qw + 1) := le_trans hs.2.le (min_le_right _ _)
      have hs0 : 0 < s := hs.1
      rw [le_div_iff₀ hden] at hs2
      have : s ^ 2 * Qw ≤ s * Qw := by
        have : s ^ 2 ≤ s := by nlinarith
        exact mul_le_mul_of_nonneg_right this hQw.le
      have hP' : 2 * s * P ≤ 2 * s * |P| := by
        have := le_abs_self P; nlinarith
      nlinarith
    · -- on the sphere the radial derivative is positive
      have hPneg : P < 0 := by
        -- a large coordinate
        have hbig : ∃ v, (n + 1) ^ 2 ≤ xs v ^ 2 := by
          by_contra hcon
          push Not at hcon
          have : A < R ^ 2 := by
            have hcard : (0 : ℝ) < Fintype.card V := by
              exact_mod_cast Fintype.card_pos_iff.2 ⟨b0⟩
            calc A = ∑ v, xs v ^ 2 := rfl
              _ < ∑ _v : V, (n + 1) ^ 2 :=
                  sum_lt_sum_of_nonempty ⟨b0, mem_univ _⟩ fun v _ => hcon v
              _ = R ^ 2 := by
                rw [sum_const, card_univ, nsmul_eq_mul, hR, mul_pow,
                  Real.sq_sqrt (Nat.cast_nonneg _)]
          linarith
        obtain ⟨vb, hvb⟩ := hbig
        have hpeel := peel (N := N) (vx := vx) B ⟨b0, hb0⟩ hup hlow xs hxsK.1
        have hH : 3 * (n + 1) ≤ hfun (N := N) (vx := vx) B xs := by
          rcases le_total 0 (xs vb) with h | h
          · have h1 : n + 1 ≤ xs vb := by nlinarith
            have := hpeel vb b0; rw [hxsK.1 b0 hb0] at this; linarith
          · have h1 : n + 1 ≤ - xs vb := by nlinarith
            have := hpeel b0 vb; rw [hxsK.1 b0 hb0] at this; linarith
        -- gap estimate
        have hwl := weighted_le (N := N) (vx := vx) hN xs
        have hsplit : ∑ v, xs v * d v = 2 * π * ∑ v ∈ univ.filter (fun v => v ∉ B), xs v -
            ∑ v, xs v * asum N vx xs v := by
          rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ B)
            (fun v => xs v * asum N vx xs v)]
          have hzero : ∑ v ∈ univ.filter (fun v => v ∈ B), xs v * asum N vx xs v = 0 :=
            sum_eq_zero fun v hv => by rw [hxsK.1 v (mem_filter.1 hv).2, zero_mul]
          rw [hzero, zero_add, ← sum_filter_add_sum_filter_not univ (fun v => v ∈ B)
            (fun v => xs v * d v)]
          have hzero2 : ∑ v ∈ univ.filter (fun v => v ∈ B), xs v * d v = 0 :=
            sum_eq_zero fun v hv => by rw [hxsK.1 v (mem_filter.1 hv).2, zero_mul]
          rw [hzero2, zero_add, ← sum_sub_distrib]
          refine sum_congr rfl fun v hv => ?_
          have hvB := (mem_filter.1 hv).2
          simp only [hd, dfn, hvB, if_false]
          ring
        have hfib : ∑ v, xs v * asum N vx xs v = ∑ c, xs (vx c) * cang N vx xs c := by
          unfold asum; exact sum_fiber_mul _ _
        have hpos : 0 < ∑ v, xs v * d v := by
          rw [hsplit, hfib]
          unfold hfun at hH
          have hπ := Real.pi_pos
          nlinarith
        have : P = - ∑ v, xs v * d v := by
          rw [hP, ← sum_neg_distrib]; refine sum_congr rfl fun v _ => ?_; simp [hw]
        linarith
      refine ⟨-2 * P / Qw, div_pos (by linarith) hQw, fun s hs => hmemK s ?_⟩
      rw [heq]
      have hs0 : 0 < s := hs.1
      have hs1 : s * Qw < -2 * P := by
        have := hs.2; rw [lt_div_iff₀ hQw] at this; linarith
      nlinarith
  obtain ⟨ε, hε, hεK⟩ := hadm
  have hmono : ∀ s ∈ Set.Ioo 0 ε, f 0 ≤ f s := by
    intro s hs
    have h1 : f 0 = G xs := by simp [hf]
    rw [h1]
    exact hmin (hεK s hs)
  have hD0 := deriv_nonneg_of_min hε hfd hmono
  have hQ0 : Q = 0 := by linarith
  intro c
  have hterm := (sum_eq_zero_iff_of_nonneg (fun c _ => mul_nonneg (by
    unfold wt
    have := kk_pos (hr0 (vx c)) (hr0 (vx (N c))) (hr0 (vx (N (N c))))
    have := hr0 (vx c); have := hr0 (vx (N c)); have := hr0 (vx (N (N c)))
    positivity) (sq_nonneg _))).1 hQ0 c (mem_univ c)
  have hapos : 0 < wt (r (vx c)) (r (vx (N c))) (r (vx (N (N c)))) / (r (vx c) + r (vx (N c))) := by
    unfold wt
    have := kk_pos (hr0 (vx c)) (hr0 (vx (N c))) (hr0 (vx (N (N c))))
    have := hr0 (vx c); have := hr0 (vx (N c)); have := hr0 (vx (N (N c)))
    positivity
  have hsq : (d (vx c) - d (vx (N c))) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hterm with h | h
    · linarith
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  linarith

end Abstract
end CirclePack


-- ===== part G1 =====

/-! ## Circle packing, part G1: signed crossings with a horizontal ray, triangles -/

namespace CirclePack
open Complex
open scoped Classical

/-- 2D cross product -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- signed crossing of an edge with endpoint heights `ya, yb` (relative to the ray) and side `c` -/
noncomputable def cr (ya yb c : ℝ) : ℤ :=
  if ya ≤ 0 ∧ 0 < yb ∧ 0 < c then 1 else if yb ≤ 0 ∧ 0 < ya ∧ c < 0 then -1 else 0

/-- signed crossing of the directed segment `a → b` with the horizontal ray from `q` to the right -/
noncomputable def crs (a b q : ℂ) : ℤ := cr (a.im - q.im) (b.im - q.im) (cross (b - a) (q - a))

lemma cr_swap (ya yb c : ℝ) : cr yb ya (-c) = - cr ya yb c := by
  unfold cr
  split_ifs <;> first | rfl | (exfalso; linarith) | omega | (simp_all)

lemma cross_swap (a b q : ℂ) : cross (a - b) (q - b) = - cross (b - a) (q - a) := by
  unfold cross; simp only [sub_re, sub_im]; ring

lemma crs_swap (a b q : ℂ) : crs b a q = - crs a b q := by
  unfold crs; rw [cross_swap]; exact cr_swap _ _ _

/-- the counting identity for a counterclockwise triangle in normalized variables -/
lemma tri_count (y0 y1 y2 c0 c1 c2 : ℝ) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hO : 0 < c0 + c1 + c2)
    (hid : c1 * y0 + c2 * y1 + c0 * y2 = 0) :
    cr y0 y1 c0 + cr y1 y2 c1 + cr y2 y0 c2 = if (0 < c0 ∧ 0 < c1 ∧ 0 < c2) then 1 else 0 := by
  rcases lt_or_gt_of_ne hy0 with h0 | h0 <;> rcases lt_or_gt_of_ne hy1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne hy2 with h2 | h2 <;> rcases lt_or_gt_of_ne hc0 with k0 | k0 <;>
  rcases lt_or_gt_of_ne hc1 with k1 | k1 <;> rcases lt_or_gt_of_ne hc2 with k2 | k2 <;>
  simp only [cr, h0.le, h1.le, h2.le, h0, h1, h2, k0, k1, k2, not_lt.2 h0.le, not_lt.2 h1.le,
    not_lt.2 h2.le, not_le.2 h0, not_le.2 h1, not_le.2 h2, not_lt.2 k0.le, not_lt.2 k1.le,
    not_lt.2 k2.le, true_and, and_true, false_and, and_false, if_true, if_false] <;>
  first
  | rfl
  | (exfalso; nlinarith [mul_comm c1 y0, mul_comm c2 y1, mul_comm c0 y2, h0, h1, h2, k0, k1, k2])

lemma cross_id (p0 p1 p2 q : ℂ) :
    cross (p2 - p1) (q - p1) * (p0.im - q.im) + cross (p0 - p2) (q - p2) * (p1.im - q.im) +
      cross (p1 - p0) (q - p0) * (p2.im - q.im) = 0 := by
  unfold cross; simp only [sub_re, sub_im]; ring

lemma cross_sum (p0 p1 p2 q : ℂ) :
    cross (p1 - p0) (q - p0) + cross (p2 - p1) (q - p1) + cross (p0 - p2) (q - p2) =
      cross (p1 - p0) (p2 - p0) := by
  unfold cross; simp only [sub_re, sub_im]; ring

/-- open triangle (for counterclockwise vertices) -/
def inTri (p0 p1 p2 q : ℂ) : Prop :=
  0 < cross (p1 - p0) (q - p0) ∧ 0 < cross (p2 - p1) (q - p1) ∧ 0 < cross (p0 - p2) (q - p2)

/-- crossing count of a counterclockwise triangle at a generic point -/
theorem crs_triangle (p0 p1 p2 q : ℂ) (hO : 0 < cross (p1 - p0) (p2 - p0))
    (hy0 : p0.im ≠ q.im) (hy1 : p1.im ≠ q.im) (hy2 : p2.im ≠ q.im)
    (hc0 : cross (p1 - p0) (q - p0) ≠ 0) (hc1 : cross (p2 - p1) (q - p1) ≠ 0)
    (hc2 : cross (p0 - p2) (q - p2) ≠ 0) :
    crs p0 p1 q + crs p1 p2 q + crs p2 p0 q = if inTri p0 p1 p2 q then 1 else 0 := by
  have key := tri_count (p0.im - q.im) (p1.im - q.im) (p2.im - q.im) (cross (p1 - p0) (q - p0))
    (cross (p2 - p1) (q - p1)) (cross (p0 - p2) (q - p2)) (sub_ne_zero.2 hy0) (sub_ne_zero.2 hy1)
    (sub_ne_zero.2 hy2) hc0 hc1 hc2 (by rw [cross_sum]; exact hO) (cross_id p0 p1 p2 q)
  unfold crs
  by_cases h : inTri p0 p1 p2 q
  · rw [if_pos h]; have h' := h; unfold inTri at h'; rw [if_pos h'] at key; exact key
  · rw [if_neg h]; have h' := h; unfold inTri at h'; rw [if_neg h'] at key; exact key

/-- the same for a clockwise triangle (traversed `p0 → p1 → p2`) -/
theorem crs_triangle_cw (p0 p1 p2 q : ℂ) (hO : cross (p1 - p0) (p2 - p0) < 0)
    (hy0 : p0.im ≠ q.im) (hy1 : p1.im ≠ q.im) (hy2 : p2.im ≠ q.im)
    (hc0 : cross (p1 - p0) (q - p0) ≠ 0) (hc1 : cross (p2 - p1) (q - p1) ≠ 0)
    (hc2 : cross (p0 - p2) (q - p2) ≠ 0) :
    crs p0 p1 q + crs p1 p2 q + crs p2 p0 q = - if inTri p0 p2 p1 q then 1 else 0 := by
  have hO' : 0 < cross (p2 - p0) (p1 - p0) := by
    have : cross (p2 - p0) (p1 - p0) = - cross (p1 - p0) (p2 - p0) := by
      unfold cross; ring
    linarith
  have h := crs_triangle p0 p2 p1 q hO' hy0 hy2 hy1
    (by rw [show q - p0 = q - p0 from rfl]; intro h; apply hc2; rw [← neg_eq_zero, ← cross_swap]; exact h)
    (by intro h; apply hc1; rw [← neg_eq_zero, ← cross_swap]; exact h)
    (by intro h; apply hc0; rw [← neg_eq_zero, ← cross_swap]; exact h)
  rw [crs_swap p2 p0, crs_swap p1 p2, crs_swap p0 p1] at h
  linarith

end CirclePack


-- ===== part G2 =====

/-! ## Circle packing, part G2: sectors of tangent disks lie in their triangles -/

namespace CirclePack
open Complex

/-- a point of the segment `QR` is outside the open disk of `P` -/
lemma seg_far {P Q R z : ℂ} {rP rQ rR : ℝ} (hPQ : ‖Q - P‖ = rP + rQ) (hPR : ‖R - P‖ = rP + rR)
    (hQR : ‖R - Q‖ = rQ + rR) (hz : z ∈ segment ℝ Q R) : rP ≤ ‖z - P‖ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have h1 : ‖Q - (s • Q + t • R)‖ = t * ‖R - Q‖ := by
    have : Q - (s • Q + t • R) = t • (Q - R) := by
      rw [show s = 1 - t by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [this, norm_smul, Real.norm_of_nonneg ht, norm_sub_rev]
  have h2 : ‖R - (s • Q + t • R)‖ = s * ‖R - Q‖ := by
    have : R - (s • Q + t • R) = s • (R - Q) := by
      rw [show t = 1 - s by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hs]
  have t1 : ‖Q - P‖ ≤ ‖Q - (s • Q + t • R)‖ + ‖(s • Q + t • R) - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have t2 : ‖R - P‖ ≤ ‖R - (s • Q + t • R)‖ + ‖(s • Q + t • R) - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [h1, hQR, hPQ] at t1
  rw [h2, hQR, hPR] at t2
  have hsplit : s * (rQ + rR) = (rQ + rR) - t * (rQ + rR) := by
    rw [show s = 1 - t by linarith]; ring
  rcases le_total (rQ - t * (rQ + rR)) 0 with h | h
  · linarith
  · linarith

/-- a point of the cone at `P` spanned by `Q, R` within distance `rP` lies in the triangle -/
lemma cone_disk_le {P Q R y : ℂ} {rP rQ rR a b : ℝ} (hP : 0 < rP) (hPQ : ‖Q - P‖ = rP + rQ)
    (hPR : ‖R - P‖ = rP + rR) (hQR : ‖R - Q‖ = rQ + rR) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y - P = a • (Q - P) + b • (R - P)) (hd : ‖y - P‖ ≤ rP) : a + b ≤ 1 := by
  by_contra hab
  push Not at hab
  have hs : 0 < a + b := by linarith
  set z := (a / (a + b)) • Q + (b / (a + b)) • R with hz
  have hzseg : z ∈ segment ℝ Q R :=
    ⟨a / (a + b), b / (a + b), div_nonneg ha hs.le, div_nonneg hb hs.le, by field_simp, rfl⟩
  have hzP : z - P = (a + b)⁻¹ • (y - P) := by
    rw [hy, hz]; simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_add]
    have hab' : ((a : ℂ) + b) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp; ring
  have hfar := seg_far hPQ hPR hQR hzseg
  rw [hzP, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at hfar
  have : (a + b)⁻¹ * ‖y - P‖ < rP := by
    calc (a + b)⁻¹ * ‖y - P‖ ≤ (a + b)⁻¹ * rP := mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hs.le)
      _ < 1 * rP := by
          apply mul_lt_mul_of_pos_right _ hP
          rw [inv_lt_one₀ hs]; exact hab
      _ = rP := one_mul _
  linarith

/-- the trigonometric identity behind the cone decomposition -/
lemma sin_cone (θ τ : ℝ) :
    (Real.sin (θ - τ) : ℂ) + Real.sin τ * Complex.exp (-(θ * I)) =
      Real.sin θ * Complex.exp (-(τ * I)) := by
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [show -( (θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      show -( (τ : ℂ) * I) = ((-τ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.sin_sub, Real.cos_neg,
      Real.cos_neg]
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero]
    rw [show -( (θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      show -( (τ : ℂ) * I) = ((-τ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg]
    ring

/-- a direction between `u` and `u e^{-iθ}` is a nonnegative combination of them -/
lemma cone_decomp (u : ℂ) {l1 l2 θ τ ρ : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hθ : 0 < θ)
    (hθπ : θ < Real.pi) (hτ0 : 0 ≤ τ) (hτθ : τ ≤ θ) (hρ : 0 ≤ ρ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (ρ : ℂ) * (u * Complex.exp (-(τ * I))) =
        a • ((l1 : ℂ) * u) + b • ((l2 : ℂ) * (u * Complex.exp (-(θ * I)))) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  refine ⟨ρ * Real.sin (θ - τ) / (l1 * Real.sin θ), ρ * Real.sin τ / (l2 * Real.sin θ),
    div_nonneg (mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      (by positivity),
    div_nonneg (mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi hτ0 (by linarith)))
      (by positivity), ?_⟩
  have key := sin_cone θ τ
  have hs' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hl1' : (l1 : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
  have hl2' : (l2 : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
  calc (ρ : ℂ) * (u * Complex.exp (-(τ * I)))
      = (ρ : ℂ) * u * (((Real.sin θ : ℂ) * Complex.exp (-(τ * I))) / (Real.sin θ : ℂ)) := by
        field_simp
    _ = (ρ : ℂ) * u * (((Real.sin (θ - τ) : ℂ) + (Real.sin τ : ℂ) * Complex.exp (-(θ * I))) /
          (Real.sin θ : ℂ)) := by rw [key]
    _ = _ := by
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp

/-- every unit complex number is `exp (-τ i)` with `0 ≤ τ < 2π` -/
lemma unit_eq_exp_neg (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < 2 * Real.pi ∧ w = Complex.exp (-(τ * I)) := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have harg := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at harg
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  rcases lt_or_ge 0 (Complex.arg w) with h | h
  · refine ⟨2 * Real.pi - Complex.arg w, by linarith, by linarith, harg.symm.trans ?_⟩
    have e1 : -(((2 * Real.pi - Complex.arg w : ℝ) : ℂ) * I) =
        (Complex.arg w : ℂ) * I + (-(2 * Real.pi * I)) := by
      push_cast; ring
    rw [e1, Complex.exp_add]
    have e2 : Complex.exp (-(2 * Real.pi * I)) = 1 := by
      rw [show -(2 * Real.pi * I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-1)
    rw [e2, mul_one]
  · refine ⟨-Complex.arg w, by linarith, by linarith [Real.pi_pos], harg.symm.trans ?_⟩
    congr 1; push_cast; ring

end CirclePack


-- ===== part G3 =====

/-! ## Circle packing, part G3: generic points in open sets -/

namespace CirclePack
open Complex
open scoped Classical

lemma exists_avoid_Ioo (a b : ℝ) (hab : a < b) (S : Finset ℝ) : ∃ x, a < x ∧ x < b ∧ x ∉ S := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨x, hx, hxS⟩ := (hinf.diff (S.finite_toSet)).nonempty
  exact ⟨x, hx.1, hx.2, hxS⟩

/-- inside a nonempty open set there is a point off finitely many horizontal lines and
finitely many lines through segments -/
theorem exists_generic {Uo : Set ℂ} (hU : IsOpen Uo) (hne : Uo.Nonempty) (Y : Finset ℝ)
    (L : Finset (ℂ × ℂ)) (hL : ∀ l ∈ L, l.1 ≠ l.2) :
    ∃ q ∈ Uo, (∀ y ∈ Y, q.im ≠ y) ∧ ∀ l ∈ L, cross (l.2 - l.1) (q - l.1) ≠ 0 := by
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU q0 hq0
  set Y' : Finset ℝ := Y ∪ L.image (fun l => l.1.im) ∪ L.image (fun l => l.2.im) with hY'
  obtain ⟨y, hy1, hy2, hyY⟩ := exists_avoid_Ioo (q0.im - ε / 2) (q0.im + ε / 2) (by linarith) Y'
  set X : Finset ℝ := L.image (fun l => l.1.re + (l.2.re - l.1.re) * (y - l.1.im) / (l.2.im - l.1.im))
    with hX
  obtain ⟨x, hx1, hx2, hxX⟩ := exists_avoid_Ioo (q0.re - ε / 2) (q0.re + ε / 2) (by linarith) X
  refine ⟨⟨x, y⟩, hball ?_, fun y' hy' => ?_, fun l hl => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have h1 : |x - q0.re| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |y - q0.im| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    calc ‖(⟨x, y⟩ : ℂ) - q0‖ ≤ |((⟨x, y⟩ : ℂ) - q0).re| + |((⟨x, y⟩ : ℂ) - q0).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |x - q0.re| + |y - q0.im| := by simp
      _ < ε := by linarith
  · intro h; apply hyY; simp only [hY', Finset.mem_union]; left; left; simpa [← h] using hy'
  · have hy1' : y ≠ l.1.im := by
      intro h; apply hyY; simp only [hY', Finset.mem_union, Finset.mem_image]; left; right
      exact ⟨l, hl, h.symm⟩
    unfold cross
    simp only [sub_re, sub_im]
    by_cases him : l.2.im = l.1.im
    · rw [him, sub_self, zero_mul, sub_zero]
      have hre : l.2.re ≠ l.1.re := by
        intro hre; exact hL l hl (Complex.ext hre.symm him.symm)
      exact mul_ne_zero (sub_ne_zero.2 hre) (sub_ne_zero.2 hy1')
    · intro h0
      apply hxX
      simp only [hX, Finset.mem_image]
      refine ⟨l, hl, ?_⟩
      have hd : l.2.im - l.1.im ≠ 0 := sub_ne_zero.2 him
      field_simp
      first | linear_combination h0 | linear_combination -h0

end CirclePack


-- ===== part L1 =====

/-! ## Circle packing, part L1: triangulation basics, integer flows, dual map, primal exactness -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Basics
variable {D : Type} [Fintype D] (T : DartMap D)

lemma src_phi (d : D) : T.src (T.φ d) = T.dst d := T.src_φ d

lemma dst_def (d : D) : T.dst d = T.src (T.α d) := rfl

lemma face_phi (d : D) : T.face (T.φ d) = T.face d := T.face_φ d

lemma phi_alpha (d : D) : T.φ (T.α d) = T.σ d := by
  simp [DartMap.φ, Equiv.Perm.mul_apply, T.α_sq]

lemma src_sigma (d : D) : T.src (T.σ d) = T.src d := T.src_σ d

/-- the dart before `d` in its face -/
lemma phi_sq_sigma (hT : T.IsTriangulation) (d : D) : T.φ (T.φ (T.σ d)) = T.α d := by
  have := tri_φ_sq_σ T hT d
  simpa [pow_two, Equiv.Perm.mul_apply] using this

lemma phi3 (hT : T.IsTriangulation) (d : D) : T.φ (T.φ (T.φ d)) = d := tri_φ_cubed T hT d

lemma phi_ne (hT : T.IsTriangulation) (d : D) : T.φ d ≠ d := by
  intro h
  have h1 := congrArg T.src h
  rw [src_phi] at h1
  exact hT.2.1.1 d h1.symm

lemma phi_phi_ne (hT : T.IsTriangulation) (d : D) : T.φ (T.φ d) ≠ d := by
  intro h
  have h1 := congrArg T.φ h
  rw [phi3 T hT] at h1
  exact phi_ne T hT d h1.symm

lemma face_darts (hT : T.IsTriangulation) (d x : D) (hx : T.face x = T.face d) :
    x = d ∨ x = T.φ d ∨ x = T.φ (T.φ d) := by
  rcases tri_face_darts T hT d x hx with h | h | h
  · left; exact h
  · right; left; simpa using h
  · right; right; simpa [pow_two, Equiv.Perm.mul_apply] using h

lemma face_eq_iff (hT : T.IsTriangulation) (d x : D) :
    T.face x = T.face d ↔ (x = d ∨ x = T.φ d ∨ x = T.φ (T.φ d)) := by
  constructor
  · exact face_darts T hT d x
  · rintro (h | h | h) <;> subst h
    · rfl
    · exact face_phi T d
    · rw [face_phi, face_phi]

lemma verts_ne (hT : T.IsTriangulation) (d : D) :
    T.src d ≠ T.src (T.φ d) ∧ T.src (T.φ d) ≠ T.src (T.φ (T.φ d)) ∧
      T.src (T.φ (T.φ d)) ≠ T.src d := by
  have h1 := hT.2.1.1 d
  have h2 := hT.2.1.1 (T.φ d)
  have h3 := hT.2.1.1 (T.φ (T.φ d))
  rw [← src_phi] at h1 h2 h3
  rw [phi3 T hT] at h3
  exact ⟨h1, h2, h3⟩

lemma face_alpha_ne (hT : T.IsTriangulation) (d : D) : T.face (T.α d) ≠ T.face d :=
  fun h => tri_face_ne_α T hT d h.symm

/-- the three darts of a face, as a finset, have card 3 -/
lemma card_face (hT : T.IsTriangulation) (d : D) :
    (univ.filter (fun x => T.face x = T.face d)).card = 3 := by
  have : univ.filter (fun x => T.face x = T.face d) = {d, T.φ d, T.φ (T.φ d)} := by
    ext x; simp [face_eq_iff T hT]
  rw [this]
  have h1 := phi_ne T hT d
  have h2 := phi_phi_ne T hT d
  have h3 : T.φ (T.φ d) ≠ T.φ d := fun h => phi_ne T hT (T.φ d) h
  rw [card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]), card_pair (Ne.symm h3)]

/-- `|D| = 3 F` -/
lemma card_eq_three_F (hT : T.IsTriangulation) : Fintype.card D = 3 * T.F := by
  have h : Fintype.card D = ∑ f : T.Face, (univ.filter (fun x => T.face x = f)).card := by
    rw [← card_univ, ← Finset.card_eq_sum_card_fiberwise (f := T.face) (fun x _ => mem_univ _)]
  rw [h]
  have : ∀ f : T.Face, (univ.filter (fun x => T.face x = f)).card = 3 := by
    intro f
    induction f using Quotient.ind with
    | _ d => exact card_face T hT d
  simp only [this, sum_const, card_univ, smul_eq_mul]
  rw [DartMap.F, numCycles_eq_card]; ring

/-- `|D| = 6 V - 12` -/
lemma card_eq (hT : T.IsTriangulation) : Fintype.card D + 12 = 6 * T.V := by
  have h1 := card_eq_three_F T hT
  have h2 := T.two_mul_E
  have h3 := hT.1.2
  omega

end Basics

section Flow
variable {D : Type} [Fintype D] (T : DartMap D)

/-- unit flow along a dart -/
noncomputable def eflow (d : D) : D → ℤ := fun x => (if x = d then 1 else 0) - (if x = T.α d then 1 else 0)

lemma eflow_anti (d x : D) : eflow T d (T.α x) = - eflow T d x := by
  unfold eflow
  have hne : T.α d ≠ d := T.α_ne d
  by_cases e1 : x = d
  · subst e1; simp [hne, hne.symm, T.α_sq]
  · by_cases e2 : x = T.α d
    · subst e2; simp [hne, hne.symm, T.α_sq]
    · have e3 : T.α x ≠ d := fun h => e2 (by rw [← h, T.α_sq])
      have e4 : T.α x ≠ T.α d := fun h => e1 (T.α.injective h)
      simp [e1, e2, e3, e4]

lemma eflow_div (d : D) (v : T.Vert) :
    ∑ x ∈ univ.filter (fun x => T.src x = v), eflow T d x =
      (if T.src d = v then 1 else 0) - (if T.dst d = v then 1 else 0) := by
  unfold eflow
  rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and, dst_def]
  by_cases h1 : T.src d = v <;> by_cases h2 : T.src (T.α d) = v <;> simp [h1, h2]

/-- an antisymmetric integer flow along any walk -/
lemma walk_flow {u w : T.Vert} (W : T.graph.Walk u w) :
    ∃ f : D → ℤ, (∀ x, f (T.α x) = - f x) ∧
      ∀ v, ∑ x ∈ univ.filter (fun x => T.src x = v), f x =
        (if u = v then 1 else 0) - (if w = v then 1 else 0) := by
  induction W with
  | nil => exact ⟨fun _ => 0, fun _ => by simp, fun v => by simp⟩
  | @cons a b c h W ih =>
    obtain ⟨f, hf1, hf2⟩ := ih
    obtain ⟨-, d, hd1, hd2⟩ := h
    refine ⟨fun x => eflow T d x + f x, fun x => by simp only [eflow_anti, hf1]; ring, fun v => ?_⟩
    rw [sum_add_distrib, eflow_div, hf2, hd1, hd2]
    ring

/-- integer flows with prescribed divergence exist on a connected map -/
theorem int_flow (hc : T.graph.Connected) (b : T.Vert → ℤ) (hb : ∑ v, b v = 0) :
    ∃ m : D → ℤ, (∀ x, m (T.α x) = - m x) ∧
      ∀ v, ∑ x ∈ univ.filter (fun x => T.src x = v), m x = b v := by
  obtain ⟨v0⟩ := hc.nonempty
  have hw : ∀ u : T.Vert, ∃ f : D → ℤ, (∀ x, f (T.α x) = - f x) ∧
      ∀ v, ∑ x ∈ univ.filter (fun x => T.src x = v), f x =
        (if u = v then 1 else 0) - (if v0 = v then 1 else 0) := by
    intro u
    obtain ⟨W⟩ := hc.preconnected u v0
    exact walk_flow T W
  choose f hf1 hf2 using hw
  refine ⟨fun x => ∑ u, b u * f u x, fun x => ?_, fun v => ?_⟩
  · rw [← sum_neg_distrib]; refine sum_congr rfl fun u _ => ?_; rw [hf1]; ring
  · rw [sum_comm]
    simp_rw [← mul_sum, hf2, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hb, zero_mul, sub_zero]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]
end Flow

section Dual
variable {D : Type} [Fintype D] (T : DartMap D)

/-- the dual map: faces become vertices -/
def dualMap : DartMap D where
  α := T.α
  σ := T.φ
  α_sq := T.α_sq
  α_ne := T.α_ne

lemma dual_phi : (dualMap T).φ = T.σ := by
  ext d
  simp [DartMap.φ, dualMap, Equiv.Perm.mul_apply, T.α_sq]

lemma dual_src (d : D) : (dualMap T).src d = T.face d := rfl

/-- vertices of the dual = faces -/
lemma dual_V : (dualMap T).V = T.F := rfl

lemma dual_F : (dualMap T).F = T.V := by
  unfold DartMap.F DartMap.V
  rw [dual_phi]

lemma dual_E : (dualMap T).E = T.E := rfl

lemma dual_connected (hg : T.IsGenusZero) : (dualMap T).graph.Connected := by
  obtain ⟨⟨d0⟩, -⟩ := hg.1
  have hker := finrank_ker_cobdry_le_one T hg.1
  set f0 : T.Face := T.face d0
  set S : Set T.Face := {g | (dualMap T).graph.Reachable f0 g} with hS
  -- the indicator of S is in the kernel of cobdry
  set h : T.Face → ℝ := fun g => if g ∈ S then 1 else 0 with hh
  have hstep : ∀ d : D, (T.face d ∈ S ↔ T.face (T.α d) ∈ S) := by
    intro d
    by_cases heq : T.face d = T.face (T.α d)
    · rw [heq]
    · have hadj : (dualMap T).graph.Adj (T.face d) (T.face (T.α d)) :=
        ⟨heq, d, rfl, rfl⟩
      exact ⟨fun h1 => h1.trans hadj.reachable, fun h1 => h1.trans hadj.symm.reachable⟩
  have hhk : h ∈ LinearMap.ker (cobdry T) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext; funext d
    show h (T.face d) - h (T.face (T.α d)) = 0
    simp only [hh]
    by_cases h1 : T.face d ∈ S
    · rw [if_pos h1, if_pos ((hstep d).1 h1)]; ring
    · rw [if_neg h1, if_neg (fun h2 => h1 ((hstep d).2 h2))]; ring
  have h1k : (fun _ => (1 : ℝ)) ∈ LinearMap.ker (cobdry T) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext; funext d
    show (1 : ℝ) - 1 = 0
    ring
  have hall : ∀ g : T.Face, g ∈ S := by
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hker
    obtain ⟨a, ha⟩ := hv ⟨_, h1k⟩
    obtain ⟨b, hb⟩ := hv ⟨_, hhk⟩
    have ha' : ∀ g, a * (v : T.Face → ℝ) g = 1 := fun g => by
      have := congrArg (fun w : LinearMap.ker (cobdry T) => (w : T.Face → ℝ) g) ha
      simpa using this
    have hb' : ∀ g, b * (v : T.Face → ℝ) g = h g := fun g => by
      have := congrArg (fun w : LinearMap.ker (cobdry T) => (w : T.Face → ℝ) g) hb
      simpa using this
    have hf0 : h f0 = 1 := by
      show (if f0 ∈ S then (1:ℝ) else 0) = 1
      rw [if_pos (show f0 ∈ S from SimpleGraph.Reachable.refl f0)]
    have ha0 : a ≠ 0 := by
      intro h0; have := ha' f0; rw [h0, zero_mul] at this; norm_num at this
    have hv' : ∀ g, (v : T.Face → ℝ) g = a⁻¹ := fun g => by
      field_simp; linarith [ha' g]
    have hconst : ∀ g, h g = h f0 := fun g => by rw [← hb' g, ← hb' f0, hv' g, hv' f0]
    intro g
    have hg1 : h g = 1 := by rw [hconst g, hf0]
    by_contra hng
    simp [hh, hng] at hg1
  exact { preconnected := fun g1 g2 => (hall g1).symm.trans (hall g2), nonempty := ⟨f0⟩ }

lemma dual_genusZero (hg : T.IsGenusZero) : (dualMap T).IsGenusZero := by
  refine ⟨⟨hg.1.1, dual_connected T hg⟩, ?_⟩
  rw [dual_V, dual_F, dual_E]; have := hg.2; omega

/-- primal exactness: an antisymmetric cochain with zero face sums is a vertex coboundary -/
theorem exists_vertex_potential (hg : T.IsGenusZero) (c : D → ℝ) (hanti : ∀ d, c (T.α d) = - c d)
    (hface : ∀ f : T.Face, ∑ d ∈ univ.filter (fun d => T.face d = f), c d = 0) :
    ∃ p : T.Vert → ℝ, ∀ d : D, p (T.dst d) - p (T.src d) = c d := by
  obtain ⟨g, hg'⟩ := exists_face_potential (dualMap T) (dual_genusZero T hg) c hanti hface
  have hφσ := dual_phi T
  -- transport `g` to a function on vertices
  have hwd : ∀ a b : D, T.σ.SameCycle a b → g ((dualMap T).face a) = g ((dualMap T).face b) := by
    intro a b hab
    congr 1
    apply (toOrbit_eq_iff _ a b).2
    rw [hφσ]; exact hab
  let p : T.Vert → ℝ := fun v => Quotient.liftOn v (fun a => - g ((dualMap T).face a))
    (fun a b hab => by simp only [neg_inj]; exact hwd a b hab)
  refine ⟨p, fun d => ?_⟩
  have h1 : p (T.src d) = - g ((dualMap T).face d) := rfl
  have h2 : p (T.dst d) = - g ((dualMap T).face (T.α d)) := rfl
  have h3 : (dualMap T).α d = T.α d := rfl
  rw [h1, h2, ← hg' d, h3]
  ring

end Dual
end CirclePack


-- ===== part L2 =====

/-! ## Circle packing, part L2: dart directions from face frames (exactness + integer flow) -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Frames
variable {D : Type} [Fintype D] (T : DartMap D)

/-- representative dart of a face -/
noncomputable def rep (f : T.Face) : D := Quotient.out f

lemma face_rep (f : T.Face) : T.face (rep T f) = f := Quotient.out_eq f

variable (θ : D → ℝ) (o : T.Face)

/-- offset of a dart inside its face frame -/
noncomputable def beta (d : D) : ℝ :=
  if d = rep T (T.face d) then 0
  else if d = T.φ (rep T (T.face d)) then Real.pi - θ (T.φ (rep T (T.face d)))
  else 2 * Real.pi - θ (T.φ (rep T (T.face d))) - θ (T.φ (T.φ (rep T (T.face d))))

/-- wrap number when passing from `d` to `φ d` -/
noncomputable def wrap (d : D) : ℤ :=
  if d = T.φ (T.φ (rep T (T.face d))) then (if T.face d = o then -1 else 1) else 0

variable {T θ o}

lemma beta_phi (hT : T.IsTriangulation)
    (hin : ∀ d, T.face d ≠ o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = Real.pi)
    (hout : ∀ d, T.face d = o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = 5 * Real.pi) (d : D) :
    beta T θ (T.φ d) = beta T θ d + Real.pi - θ (T.φ d) - 2 * Real.pi * wrap T o d := by
  obtain ⟨e, he⟩ : ∃ e, rep T (T.face d) = e := ⟨_, rfl⟩
  have hfe : T.face e = T.face d := he ▸ face_rep T _
  have hrφ : rep T (T.face (T.φ d)) = e := by rw [face_phi]; exact he
  have hne1 := phi_ne T hT e
  have hne2 := phi_phi_ne T hT e
  have hne3 : T.φ (T.φ e) ≠ T.φ e := phi_ne T hT (T.φ e)
  unfold beta wrap
  rw [hrφ, he]
  rcases face_darts T hT e d hfe.symm with h | h | h
  · rw [h]
    simp [hne1, Ne.symm hne1, hne2, Ne.symm hne2, hne3]
  · rw [h]
    simp [hne1, Ne.symm hne1, hne3, Ne.symm hne3, hne2]
    ring
  · rw [h, phi3 T hT]
    simp only [hne2, hne3, if_false, if_true]
    by_cases ho : T.face (T.φ (T.φ e)) = o
    · have := hout e (by rwa [face_phi, face_phi] at ho)
      simp only [ho, if_true]
      push_cast; linarith
    · have := hin e (by intro h'; apply ho; rw [face_phi, face_phi]; exact h')
      simp only [ho, if_false]
      push_cast; linarith

end Frames
end CirclePack


-- ===== part L3 =====

/-! ## Circle packing, part L3: existence of dart directions -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Dirs
variable {D : Type} [Fintype D] {T : DartMap D} {θ : D → ℝ} {o : T.Face}

lemma sum_fiber_sigma (f : D → ℝ) (v : T.Vert) :
    ∑ d ∈ univ.filter (fun d => T.src d = v), f (T.σ d) =
      ∑ d ∈ univ.filter (fun d => T.src d = v), f d := by
  apply Finset.sum_nbij' (fun d => T.σ d) (fun d => T.σ⁻¹ d)
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rw [src_sigma]; exact hd
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    rw [← hd, ← src_sigma T (T.σ⁻¹ d)]; simp
  · intro d _; simp
  · intro d _; simp
  · intro d _; rfl

lemma sum_wrap (hT : T.IsTriangulation) : ∑ d, (wrap T o d : ℤ) = (T.F : ℤ) - 2 := by
  rw [← Finset.sum_fiberwise univ T.face (fun d => (wrap T o d : ℤ))]
  have hper : ∀ f : T.Face, ∑ d ∈ univ.filter (fun d => T.face d = f), (wrap T o d : ℤ) =
      if f = o then -1 else 1 := by
    intro f
    set e := rep T f with he
    have hfe : T.face e = f := face_rep T f
    have hset : univ.filter (fun d => T.face d = f) = {e, T.φ e, T.φ (T.φ e)} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hfe]; exact face_eq_iff T hT e x
    have hne1 := phi_ne T hT e
    have hne2 := phi_phi_ne T hT e
    have hne3 : T.φ (T.φ e) ≠ T.φ e := phi_ne T hT (T.φ e)
    rw [hset, sum_insert (by simp [Ne.symm hne1, Ne.symm hne2]),
      sum_pair (Ne.symm hne3)]
    have h1 : T.face (T.φ e) = f := by rw [face_phi, hfe]
    have h2 : T.face (T.φ (T.φ e)) = f := by rw [face_phi, face_phi, hfe]
    unfold wrap
    rw [hfe, h1, h2, ← he]
    simp [hne1, hne2, hne3, Ne.symm hne2, Ne.symm hne3]
  have hcard : (univ.filter (fun f : T.Face => f = o)).card = 1 := by
    rw [filter_eq' univ o]; simp
  have hcard2 : (univ.filter (fun f : T.Face => ¬ f = o)).card = T.F - 1 := by
    rw [filter_ne' univ o, card_erase_of_mem (mem_univ _), card_univ]
    rw [DartMap.F, numCycles_eq_card]
  have hF : 1 ≤ T.F := by
    rw [DartMap.F, numCycles_eq_card]; exact Fintype.card_pos_iff.2 ⟨o⟩
  rw [sum_congr rfl fun f _ => hper f, sum_ite, sum_const, sum_const, hcard, hcard2]
  simp
  omega

/-- existence of dart directions -/
theorem dirs_exist (hT : T.IsTriangulation)
    (hin : ∀ d, T.face d ≠ o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = Real.pi)
    (hout : ∀ d, T.face d = o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = 5 * Real.pi)
    (hvert : ∀ v, ∑ d ∈ univ.filter (fun d => T.src d = v), θ d = 2 * Real.pi) :
    ∃ ψ : D → ℝ, (∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k) ∧
      (∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k) := by
  have hg := hT.1
  set enc := Fintype.equivFin D
  set tt : D → ℤ := fun d => if (enc d : ℕ) < enc (T.α d) then 0 else 1 with htt
  have htt1 : ∀ d, tt d + tt (T.α d) = 1 := by
    intro d
    have hne : (enc d : ℕ) ≠ enc (T.α d) := by
      intro h; exact T.α_ne d (enc.injective (Fin.ext h)).symm
    simp only [htt, T.α_sq]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  set W : T.Vert → ℤ := fun v => ∑ d ∈ univ.filter (fun d => T.src d = v), wrap T o (T.α d)
    with hW
  set b : T.Vert → ℤ := fun v => (∑ d ∈ univ.filter (fun d => T.src d = v), tt d) - 1 - W v
    with hb
  have hbsum : ∑ v, b v = 0 := by
    have e1 : ∑ v, ∑ d ∈ univ.filter (fun d => T.src d = v), tt d = ∑ d, tt d :=
      Finset.sum_fiberwise univ T.src tt
    have e2 : ∑ v, W v = ∑ d, (wrap T o (T.α d) : ℤ) :=
      Finset.sum_fiberwise univ T.src (fun d => (wrap T o (T.α d) : ℤ))
    have e3 : ∑ d, (wrap T o (T.α d) : ℤ) = ∑ d, (wrap T o d : ℤ) :=
      Equiv.sum_comp T.α (fun d => (wrap T o d : ℤ))
    have e4 : 2 * ∑ d, tt d = Fintype.card D := by
      have : ∑ d, tt d = ∑ d, tt (T.α d) := (Equiv.sum_comp T.α tt).symm
      have h2 : ∑ d, (tt d + tt (T.α d)) = ∑ _d : D, (1 : ℤ) := sum_congr rfl fun d _ => htt1 d
      rw [sum_add_distrib, ← this, sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
      linarith
    have e5 := T.two_mul_E
    have e6 := hg.2
    have e7 := sum_wrap (o := o) hT
    simp only [hb, sum_sub_distrib, e1, e2, e3, e7, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (Fintype.card T.Vert : ℤ) = T.V := by rw [DartMap.V, numCycles_eq_card]
    rw [this]
    have e5' : (2 * T.E : ℤ) = Fintype.card D := by exact_mod_cast e5
    have e6' : (T.V : ℤ) + T.F = T.E + 2 := by exact_mod_cast e6
    linarith
  obtain ⟨m, hm1, hm2⟩ := int_flow T hg.1.2 b hbsum
  set n : D → ℤ := fun d => (1 - 2 * tt d) + 2 * m d with hn
  have hn1 : ∀ d, n (T.α d) = - n d := by
    intro d; simp only [hn, hm1]; have := htt1 d; linarith
  set c : D → ℝ := fun d => beta T θ (T.α d) - beta T θ d + Real.pi * n d with hc
  have hc1 : ∀ d, c (T.α d) = - c d := by
    intro d; simp only [hc, T.α_sq, hn1]; push_cast; ring
  have hbp := beta_phi (T := T) (θ := θ) (o := o) hT hin hout
  have hc2 : ∀ v : T.Vert, ∑ d ∈ univ.filter (fun d => T.src d = v), c d = 0 := by
    intro v
    -- beta (α d) in terms of beta (σ d)
    have hrel : ∀ d, beta T θ (T.α d) = beta T θ (T.σ d) - Real.pi + θ (T.σ d) +
        2 * Real.pi * wrap T o (T.α d) := by
      intro d
      have := hbp (T.α d)
      rw [phi_alpha] at this
      linarith
    set k : ℝ := ((univ.filter (fun d => T.src d = v)).card : ℝ) with hk
    have s1 : ∑ d ∈ univ.filter (fun d => T.src d = v), (beta T θ (T.α d) - beta T θ d) =
        - k * Real.pi + 2 * Real.pi + 2 * Real.pi * W v := by
      simp only [hrel]
      have := sum_fiber_sigma (T := T) (fun d => beta T θ d) v
      have h2 := sum_fiber_sigma (T := T) θ v
      rw [hvert] at h2
      simp only [sum_sub_distrib, sum_add_distrib, h2, this, sum_const, nsmul_eq_mul,
        ← mul_sum, hW]
      push_cast; ring
    have s2 : ∑ d ∈ univ.filter (fun d => T.src d = v), ((n d : ℤ) : ℝ) =
        k - 2 - 2 * W v := by
      have : ∑ d ∈ univ.filter (fun d => T.src d = v), n d =
          ((univ.filter (fun d => T.src d = v)).card : ℤ) - 2 - 2 * W v := by
        simp only [hn, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm2, hb, sum_const,
          nsmul_eq_mul, mul_one]
        ring
      rw [← Int.cast_sum, this]; push_cast; ring
    simp only [hc, sum_add_distrib, ← mul_sum]
    rw [s1, s2]; ring
  obtain ⟨g, hg'⟩ := exists_face_potential T hg c hc1 hc2
  refine ⟨fun d => g (T.face d) + beta T θ d, fun d => ⟨tt d - 1 - m d, ?_⟩, fun d => ⟨- wrap T o d, ?_⟩⟩
  · have := hg' d
    simp only [hc, hn] at this
    push_cast at this ⊢
    linarith
  · simp only
    rw [face_phi, hbp d]
    push_cast; ring

end Dirs
end CirclePack


-- ===== part L4 =====

/-! ## Circle packing, part L4: edge vectors, positions and orientation of the faces -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

lemma cross_eq_im (x y : ℂ) : cross x y = (starRingEnd ℂ x * y).im := by
  unfold cross; simp [mul_im]; ring

lemma exp_I_add_pi_int (t : ℝ) (k : ℤ) :
    Complex.exp (((t + Real.pi + 2 * Real.pi * k : ℝ) : ℂ) * I) = - Complex.exp ((t : ℂ) * I) := by
  have : (((t + Real.pi + 2 * Real.pi * k : ℝ) : ℂ) * I) =
      (t : ℂ) * I + Real.pi * I + k * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  ring

lemma norm_exp_real_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- the triangle of three tangent circles closes up -/
lemma tri_close {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a + b : ℝ) : ℂ) - ((b + c : ℝ) : ℂ) * Complex.exp (((-ang b c a : ℝ) : ℂ) * I) -
      ((c + a : ℝ) : ℂ) * Complex.exp (((ang a b c : ℝ) : ℂ) * I) = 0 := by
  have hcA := cos_ang ha hb hc
  have hsA := sin_ang ha hb hc
  have hcB := cos_ang hb hc ha
  have hsB := sin_ang hb hc ha
  rw [kk_perm] at hsB
  have hab : a + b ≠ 0 := by positivity
  have hac : a + c ≠ 0 := by positivity
  have hbc : b + c ≠ 0 := by positivity
  apply Complex.ext
  · simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      zero_re]
    rw [Real.cos_neg, hcA, hcB]
    field_simp
    ring
  · simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
      zero_im]
    rw [Real.sin_neg, hsA, hsB]
    field_simp
    ring

section Pos
variable {D : Type} [Fintype D] (T : DartMap D) (r : T.Vert → ℝ) (ψ : D → ℝ)

/-- unit direction of a dart -/
noncomputable def U (d : D) : ℂ := Complex.exp ((ψ d : ℂ) * I)

/-- edge vector of a dart -/
noncomputable def zz (d : D) : ℂ := ((r (T.src d) + r (T.dst d) : ℝ) : ℂ) * U ψ d

variable {T r ψ}
variable {θ : D → ℝ} {o : T.Face}

lemma U_norm (d : D) : ‖U ψ d‖ = 1 := norm_exp_real_I _

lemma U_alpha (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k) (d : D) :
    U ψ (T.α d) = - U ψ d := by
  obtain ⟨k, hk⟩ := h1 d
  unfold U; rw [hk]; exact exp_I_add_pi_int _ _

lemma U_phi (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k) (d : D) :
    U ψ (T.φ d) = - (U ψ d * Complex.exp (((-θ (T.φ d) : ℝ) : ℂ) * I)) := by
  obtain ⟨k, hk⟩ := h2 d
  unfold U; rw [hk]
  have := exp_I_add_pi_int (ψ d - θ (T.φ d)) k
  rw [show ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k = ψ d - θ (T.φ d) + Real.pi + 2 * Real.pi * k
    by ring, this, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma zz_alpha (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k) (d : D) :
    zz T r ψ (T.α d) = - zz T r ψ d := by
  unfold zz; rw [U_alpha h1]
  have : T.src (T.α d) = T.dst d := rfl
  have h2 : T.dst (T.α d) = T.src d := by simp [dst_def, T.α_sq]
  rw [this, h2, add_comm (r (T.dst d))]; ring

lemma zz_norm (hr : ∀ v, 0 < r v) (d : D) : ‖zz T r ψ d‖ = r (T.src d) + r (T.dst d) := by
  unfold zz
  rw [norm_mul, U_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  have := hr (T.src d); have := hr (T.dst d); positivity

/-- inner faces close up -/
lemma zz_face_inner (hT : T.IsTriangulation) (hr : ∀ v, 0 < r v)
    (hθ : ∀ d, T.face d ≠ o → θ d = ang (r (T.src d)) (r (T.src (T.φ d))) (r (T.src (T.φ (T.φ d)))))
    (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k)
    (e : D) (he : T.face e ≠ o) :
    zz T r ψ e + zz T r ψ (T.φ e) + zz T r ψ (T.φ (T.φ e)) = 0 := by
  set a := r (T.src e)
  set b := r (T.src (T.φ e))
  set c := r (T.src (T.φ (T.φ e)))
  have ha := hr (T.src e); have hb := hr (T.src (T.φ e)); have hc := hr (T.src (T.φ (T.φ e)))
  have hf1 : T.face (T.φ e) ≠ o := by rwa [face_phi]
  have hf2 : T.face (T.φ (T.φ e)) ≠ o := by rwa [face_phi, face_phi]
  have tA := hθ e he
  have tB := hθ (T.φ e) hf1
  have tC := hθ (T.φ (T.φ e)) hf2
  rw [phi3 T hT] at tB tC
  have hsum := ang_sum ha hb hc
  have hU1 := U_phi (θ := θ) h2 e
  have hU2 := U_phi (θ := θ) h2 (T.φ e)
  unfold zz
  rw [hU2, hU1]
  have d1 : T.dst e = T.src (T.φ e) := (src_phi T e).symm
  have d2 : T.dst (T.φ e) = T.src (T.φ (T.φ e)) := (src_phi T (T.φ e)).symm
  have d3 : T.dst (T.φ (T.φ e)) = T.src e := by rw [← src_phi, phi3 T hT]
  rw [d1, d2, d3, tB, tC]
  have key := tri_close ha hb hc
  have hC : ang c a b = Real.pi - ang a b c - ang b c a := by linarith
  rw [hC]
  have e1 : Complex.exp (((-ang b c a : ℝ) : ℂ) * I) * Complex.exp (((-(Real.pi - ang a b c - ang b c a) : ℝ) : ℂ) * I)
      = - Complex.exp (((ang a b c : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    have : (((-ang b c a : ℝ) : ℂ) * I) + (((-(Real.pi - ang a b c - ang b c a) : ℝ) : ℂ) * I) =
        ((ang a b c : ℝ) : ℂ) * I - Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have : ((a + b : ℝ) : ℂ) * U ψ e +
      ((b + c : ℝ) : ℂ) * -(U ψ e * Complex.exp (((-ang b c a : ℝ) : ℂ) * I)) +
      ((c + a : ℝ) : ℂ) * -(-(U ψ e * Complex.exp (((-ang b c a : ℝ) : ℂ) * I)) *
        Complex.exp (((-(Real.pi - ang a b c - ang b c a) : ℝ) : ℂ) * I)) =
      U ψ e * (((a + b : ℝ) : ℂ) - ((b + c : ℝ) : ℂ) * Complex.exp (((-ang b c a : ℝ) : ℂ) * I) -
        ((c + a : ℝ) : ℂ) * Complex.exp (((ang a b c : ℝ) : ℂ) * I)) := by
    linear_combination (((c + a : ℝ) : ℂ) * U ψ e) * e1
  rw [this, key, mul_zero]

/-- positions of the centers -/
theorem positions_exist (hT : T.IsTriangulation) (hr : ∀ v, 0 < r v)
    (hθ : ∀ d, T.face d ≠ o → θ d = ang (r (T.src d)) (r (T.src (T.φ d))) (r (T.src (T.φ (T.φ d)))))
    (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k)
    (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k) :
    ∃ p : T.Vert → ℂ, ∀ d, p (T.dst d) - p (T.src d) = zz T r ψ d := by
  -- face sums vanish
  have hface3 : ∀ e : D, zz T r ψ e + zz T r ψ (T.φ e) + zz T r ψ (T.φ (T.φ e)) = 0 := by
    have htot : ∑ d, zz T r ψ d = 0 := by
      have h := Equiv.sum_comp T.α (zz T r ψ)
      simp only [zz_alpha h1, sum_neg_distrib] at h
      linear_combination (-1 / 2 : ℂ) * h
    intro e
    by_cases he : T.face e = o
    · -- the outer face: total minus inner faces
      have hsplit : ∑ d, zz T r ψ d = ∑ f : T.Face, ∑ d ∈ univ.filter (fun d => T.face d = f), zz T r ψ d :=
        (Finset.sum_fiberwise univ T.face (zz T r ψ)).symm
      have hinner : ∀ f : T.Face, f ≠ o → ∑ d ∈ univ.filter (fun d => T.face d = f), zz T r ψ d = 0 := by
        intro f hf
        set e' := rep T f
        have hfe : T.face e' = f := face_rep T f
        have hset : univ.filter (fun d => T.face d = f) = {e', T.φ e', T.φ (T.φ e')} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          rw [← hfe]; exact face_eq_iff T hT e' x
        rw [hset, sum_insert (by simp [Ne.symm (phi_ne T hT e'), Ne.symm (phi_phi_ne T hT e')]),
          sum_pair (Ne.symm (phi_ne T hT (T.φ e'))), ← add_assoc]
        exact zz_face_inner hT hr hθ h2 e' (by rw [hfe]; exact hf)
      rw [hsplit, ← sum_erase_add _ _ (mem_univ o), sum_eq_zero (fun f hf => hinner f (ne_of_mem_erase hf)),
        zero_add] at htot
      have hset : univ.filter (fun d => T.face d = o) = {e, T.φ e, T.φ (T.φ e)} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [← he]; exact face_eq_iff T hT e x
      rw [hset, sum_insert (by simp [Ne.symm (phi_ne T hT e), Ne.symm (phi_phi_ne T hT e)]),
        sum_pair (Ne.symm (phi_ne T hT (T.φ e))), ← add_assoc] at htot
      exact htot
    · exact zz_face_inner hT hr hθ h2 e he
  have hsumf : ∀ (g : ℂ → ℝ), (∀ x y, g (x + y) = g x + g y) → g 0 = 0 →
      ∀ f : T.Face, ∑ d ∈ univ.filter (fun d => T.face d = f), g (zz T r ψ d) = 0 := by
    intro g hadd h0 f
    set e' := rep T f
    have hfe : T.face e' = f := face_rep T f
    have hset : univ.filter (fun d => T.face d = f) = {e', T.φ e', T.φ (T.φ e')} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hfe]; exact face_eq_iff T hT e' x
    rw [hset, sum_insert (by simp [Ne.symm (phi_ne T hT e'), Ne.symm (phi_phi_ne T hT e')]),
      sum_pair (Ne.symm (phi_ne T hT (T.φ e'))), ← add_assoc, ← hadd, ← hadd, hface3 e', h0]
  obtain ⟨pr, hpr⟩ := exists_vertex_potential T hT.1 (fun d => (zz T r ψ d).re)
    (fun d => by simp [zz_alpha h1]) (hsumf Complex.re (fun x y => add_re x y) zero_re)
  obtain ⟨pi, hpi⟩ := exists_vertex_potential T hT.1 (fun d => (zz T r ψ d).im)
    (fun d => by simp [zz_alpha h1]) (hsumf Complex.im (fun x y => add_im x y) zero_im)
  refine ⟨fun v => ⟨pr v, pi v⟩, fun d => ?_⟩
  apply Complex.ext
  · simp only [sub_re]; exact hpr d
  · simp only [sub_im]; exact hpi d

end Pos
end CirclePack


-- ===== part L5 =====

/-! ## Circle packing, part L5: the disk of an inner vertex is covered by its sectors -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

section Cover
variable {D : Type} [Fintype D] {T : DartMap D} {ψ θ : D → ℝ}

lemma U_sigma (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k)
    (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k) (e : D) :
    U ψ (T.σ e) = U ψ e * Complex.exp (((-θ (T.σ e) : ℝ) : ℂ) * I) := by
  have h := U_phi (θ := θ) h2 (T.α e)
  rw [phi_alpha, U_alpha h1] at h
  rw [h]; ring

/-- cumulative angle around a vertex -/
noncomputable def cum (T : DartMap D) (θ : D → ℝ) (e0 : D) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, θ ((T.σ ^ (i + 1)) e0)

lemma U_sigma_pow (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k)
    (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k) (e0 : D) (j : ℕ) :
    U ψ ((T.σ ^ j) e0) = U ψ e0 * Complex.exp (((-cum T θ e0 j : ℝ) : ℂ) * I) := by
  induction j with
  | zero => simp [cum]
  | succ j ih =>
    have hσ : T.σ ((T.σ ^ j) e0) = (T.σ ^ (j + 1)) e0 := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [← hσ, U_sigma h1 h2, ih, mul_assoc, ← Complex.exp_add, hσ]
    congr 2
    simp only [cum, sum_range_succ]
    push_cast; ring

/-- the darts at `src e0` are `σ^(i+1) e0`, `i < vertDeg` -/
lemma darts_at (e0 : D) :
    univ.filter (fun d => T.src d = T.src e0) =
      (range (T.vertDeg (T.src e0))).image (fun i => (T.σ ^ (i + 1)) e0) := by
  have hmin := vertDeg_eq_min_period T e0
  have hpos := vertDeg_pos T (T.src e0)
  ext d
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro hd
    have hsc : T.σ.SameCycle e0 d := (toOrbit_eq_iff T.σ e0 d).1 hd.symm
    obtain ⟨k, hk0, hkd, hkmin⟩ := exists_minimal_pos_pow T.σ hsc
    have hkle : k ≤ T.vertDeg (T.src e0) := by
      by_contra hlt; push Not at hlt
      exact (hkmin _ hpos hlt).1 hmin.1
    refine ⟨k - 1, by omega, ?_⟩
    rw [show k - 1 + 1 = k by omega]; exact hkd
  · rintro ⟨i, -, rfl⟩
    have : ∀ n : ℕ, T.src ((T.σ ^ n) e0) = T.src e0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, src_sigma, ih]
    exact this _

lemma sum_darts_at (e0 : D) (g : D → ℝ) :
    ∑ d ∈ univ.filter (fun d => T.src d = T.src e0), g d = cum T g e0 (T.vertDeg (T.src e0)) := by
  rw [darts_at, sum_image]
  · rfl
  · intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h' : (T.σ ^ i) e0 = (T.σ ^ j) e0 := by
      have := congrArg T.σ.symm hij
      simpa [pow_succ', Equiv.Perm.mul_apply] using this
    exact (vertDeg_pow_eq_iff T e0 hi hj).1 h'

/-- coverage: every point of the closed disk of an inner vertex lies in one of its triangles -/
theorem cover_inner (hT : T.IsTriangulation) (r : T.Vert → ℝ) (hr : ∀ v, 0 < r v) (p : T.Vert → ℂ)
    (hp : ∀ d, p (T.dst d) - p (T.src d) = zz T r ψ d)
    (h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k)
    (h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k)
    (e0 : D) (hθ : ∀ d, T.src d = T.src e0 → 0 < θ d ∧ θ d < Real.pi)
    (hsum : ∑ d ∈ univ.filter (fun d => T.src d = T.src e0), θ d = 2 * Real.pi)
    (y : ℂ) (hy : ‖y - p (T.src e0)‖ ≤ r (T.src e0)) :
    ∃ d, T.src d = T.src e0 ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      y - p (T.src d) = a • (p (T.src (T.φ (T.φ d))) - p (T.src d)) +
        b • (p (T.src (T.φ d)) - p (T.src d)) := by
  set v := T.src e0 with hv
  set k := T.vertDeg v with hk
  have hkpos : 0 < k := vertDeg_pos T v
  have hsrc_pow : ∀ n : ℕ, T.src ((T.σ ^ n) e0) = v := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, src_sigma, ih]
  have htot : cum T θ e0 k = 2 * Real.pi := by rw [← hsum, sum_darts_at]
  -- the point itself
  by_cases hyP : y = p v
  · refine ⟨e0, rfl, 0, 0, le_rfl, le_rfl, by norm_num, ?_⟩
    rw [hyP, hv]; simp
  set ρ := ‖y - p v‖ with hρ
  have hρpos : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hyP)
  set w' : ℂ := (y - p v) / ρ / U ψ e0 with hw'
  have hU0 : U ψ e0 ≠ 0 := by intro h; have := U_norm (ψ := ψ) e0; rw [h, norm_zero] at this; norm_num at this
  have hw'n : ‖w'‖ = 1 := by
    rw [hw', norm_div, norm_div, U_norm, div_one, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
    exact div_self hρpos.ne'
  obtain ⟨τ, hτ0, hτ2, hτ⟩ := unit_eq_exp_neg w' hw'n
  -- locate τ between consecutive cumulative angles
  have hex : ∃ j, τ ≤ cum T θ e0 (j + 1) := ⟨k - 1, by rw [show k - 1 + 1 = k by omega, htot]; exact hτ2.le⟩
  set j := Nat.find hex with hj
  have hjτ : τ ≤ cum T θ e0 (j + 1) := Nat.find_spec hex
  have hjk : j < k := by
    have := Nat.find_min' hex (show τ ≤ cum T θ e0 (k - 1 + 1) by
      rw [show k - 1 + 1 = k by omega, htot]; exact hτ2.le)
    omega
  have hτj : cum T θ e0 j ≤ τ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; simp only [cum, range_zero, sum_empty]; exact hτ0
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      push Not at this; exact this.le
  set e := (T.σ ^ j) e0 with he
  set d := T.σ e with hd
  have hde : d = (T.σ ^ (j + 1)) e0 := by rw [hd, he, pow_succ', Equiv.Perm.mul_apply]
  have hdv : T.src d = v := by rw [hde]; exact hsrc_pow _
  have hev : T.src e = v := hsrc_pow j
  have hθd := hθ d hdv
  have hcum1 : cum T θ e0 (j + 1) = cum T θ e0 j + θ d := by
    simp only [cum, sum_range_succ, hde]
  -- the direction of y relative to U e
  have hUe := U_sigma_pow (θ := θ) h1 h2 e0 j
  rw [← he] at hUe
  have key : U ψ e * Complex.exp (-(((τ - cum T θ e0 j : ℝ) : ℂ) * I)) = w' * U ψ e0 := by
    calc U ψ e * Complex.exp (-(((τ - cum T θ e0 j : ℝ) : ℂ) * I))
        = U ψ e0 * (Complex.exp (((-cum T θ e0 j : ℝ) : ℂ) * I) *
            Complex.exp (-(((τ - cum T θ e0 j : ℝ) : ℂ) * I))) := by rw [hUe, mul_assoc]
      _ = U ψ e0 * Complex.exp (-((τ : ℂ) * I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = w' * U ψ e0 := by rw [hτ, mul_comm]
  have hyrep : y - p v = (ρ : ℂ) * (U ψ e * Complex.exp (-(((τ - cum T θ e0 j : ℝ) : ℂ) * I))) := by
    rw [key, hw']
    have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
    field_simp
  -- the two neighbours
  set l1 := r (T.src e) + r (T.dst e) with hl1
  set l2 := r (T.src d) + r (T.dst d) with hl2
  have hl1p : 0 < l1 := by have := hr (T.src e); have := hr (T.dst e); positivity
  have hl2p : 0 < l2 := by have := hr (T.src d); have := hr (T.dst d); positivity
  obtain ⟨a, b, ha, hb, hab⟩ := cone_decomp (U ψ e) hl1p hl2p hθd.1 hθd.2
    (show 0 ≤ τ - cum T θ e0 j by linarith) (show τ - cum T θ e0 j ≤ θ d by linarith) hρpos.le
  -- vertices of the face of d
  have hQ : p (T.dst e) - p v = (l1 : ℂ) * U ψ e := by
    rw [← hev, hp e]; rfl
  have hUd : U ψ d = U ψ e * Complex.exp (((-θ d : ℝ) : ℂ) * I) := U_sigma h1 h2 e
  have hR : p (T.dst d) - p v = (l2 : ℂ) * (U ψ e * Complex.exp (-((θ d : ℂ) * I))) := by
    rw [← hdv, hp d, hl2]
    unfold zz
    rw [hUd]
    push_cast; ring
  have hφd : T.src (T.φ d) = T.dst d := src_phi T d
  have hφφd : T.src (T.φ (T.φ d)) = T.dst e := by
    rw [hd, phi_sq_sigma T hT]; rfl
  refine ⟨d, hdv, a, b, ha, hb, ?_, ?_⟩
  · -- a + b ≤ 1 by the sector argument
    have hPQ : ‖p (T.dst e) - p v‖ = r v + r (T.dst e) := by
      rw [← hev, hp e, zz_norm hr]
    have hPR : ‖p (T.dst d) - p v‖ = r v + r (T.dst d) := by
      rw [← hdv, hp d, zz_norm hr]
    have hQR : ‖p (T.dst d) - p (T.dst e)‖ = r (T.dst e) + r (T.dst d) := by
      have h := hp (T.φ d)
      have e1 : T.dst (T.φ d) = T.dst e := by rw [← src_phi T (T.φ d), hφφd]
      rw [e1, hφd] at h
      rw [norm_sub_rev, h, zz_norm hr, hφd, e1, add_comm]
    refine cone_disk_le (hr v) hPQ hPR hQR ha hb ?_ hy
    rw [hyrep, hab, hQ, hR]
  · rw [hdv, hφφd, hφd, hyrep, hab, hQ, hR]

end Cover
end CirclePack


-- ===== part L6 =====

/-! ## Circle packing, part L6: open inner triangles are pairwise disjoint (crossing count) -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

lemma continuous_cross_right (a b : ℂ) : Continuous (fun z : ℂ => cross a (z - b)) := by
  unfold cross
  exact (continuous_const.mul (Complex.continuous_im.comp (continuous_id.sub continuous_const))).sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)))

lemma isOpen_inTri (P Q R : ℂ) : IsOpen {z | inTri P Q R z} := by
  unfold inTri
  exact (isOpen_lt continuous_const (continuous_cross_right _ _)).and
    ((isOpen_lt continuous_const (continuous_cross_right _ _)).and
      (isOpen_lt continuous_const (continuous_cross_right _ _)))

lemma isOpen_ball' (c : ℂ) (r : ℝ) : IsOpen {w : ℂ | ‖w - c‖ < r} :=
  isOpen_lt (continuous_id.sub continuous_const).norm continuous_const

lemma inTri_rot (p0 p1 p2 q : ℂ) : inTri p0 p1 p2 q ↔ inTri p1 p2 p0 q := by
  unfold inTri; tauto

lemma cross_bary1 (P Q R : ℂ) (a b : ℝ) :
    cross (Q - P) ((P + a • (Q - P) + b • (R - P)) - P) = b * cross (Q - P) (R - P) := by
  unfold cross; simp only [add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

lemma cross_bary2 (P Q R : ℂ) (a b : ℝ) :
    cross (R - Q) ((P + a • (Q - P) + b • (R - P)) - Q) = (1 - a - b) * cross (Q - P) (R - P) := by
  unfold cross; simp only [add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

lemma cross_bary3 (P Q R : ℂ) (a b : ℝ) :
    cross (P - R) ((P + a • (Q - P) + b • (R - P)) - R) = a * cross (Q - P) (R - P) := by
  unfold cross; simp only [add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

/-- strictly positive barycentric coordinates give the open triangle -/
lemma inTri_of_bary {P Q R : ℂ} (hO : 0 < cross (Q - P) (R - P)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) : inTri P Q R (P + a • (Q - P) + b • (R - P)) := by
  unfold inTri
  rw [cross_bary1, cross_bary2, cross_bary3]
  refine ⟨mul_pos hb hO, mul_pos (by linarith) hO, mul_pos ha hO⟩

/-- a generic point of the closed triangle is in the open triangle -/
lemma inTri_of_bary_generic {P Q R : ℂ} (hO : 0 < cross (Q - P) (R - P)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h1 : cross (Q - P) ((P + a • (Q - P) + b • (R - P)) - P) ≠ 0)
    (h2 : cross (R - Q) ((P + a • (Q - P) + b • (R - P)) - Q) ≠ 0)
    (h3 : cross (P - R) ((P + a • (Q - P) + b • (R - P)) - R) ≠ 0) :
    inTri P Q R (P + a • (Q - P) + b • (R - P)) := by
  unfold inTri
  rw [cross_bary1] at h1 ⊢; rw [cross_bary2] at h2 ⊢; rw [cross_bary3] at h3 ⊢
  refine ⟨lt_of_le_of_ne (mul_nonneg hb hO.le) (Ne.symm h1),
    lt_of_le_of_ne (mul_nonneg (by linarith) hO.le) (Ne.symm h2),
    lt_of_le_of_ne (mul_nonneg ha hO.le) (Ne.symm h3)⟩

/-- every neighbourhood of a point of the closed triangle meets the open triangle -/
lemma near_inTri {P Q R : ℂ} (hO : 0 < cross (Q - P) (R - P)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) {Wo : Set ℂ} (hW : IsOpen Wo)
    (hy : P + a • (Q - P) + b • (R - P) ∈ Wo) : ∃ z ∈ Wo, inTri P Q R z := by
  set y := P + a • (Q - P) + b • (R - P) with hydef
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW y hy
  set c := P + (1 / 3 : ℝ) • (Q - P) + (1 / 3 : ℝ) • (R - P) with hc
  set t : ℝ := min (1 / 2) (ε / (2 * (‖c - y‖ + 1))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  refine ⟨P + ((1 - t) * a + t / 3) • (Q - P) + ((1 - t) * b + t / 3) • (R - P), ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : P + ((1 - t) * a + t / 3) • (Q - P) + ((1 - t) * b + t / 3) • (R - P) - y =
        t • (c - y) := by
      rw [hydef, hc]
      module
    rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
    have h2 : t ≤ ε / (2 * (‖c - y‖ + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (‖c - y‖ + 1) := by positivity
    calc t * ‖c - y‖ ≤ ε / (2 * (‖c - y‖ + 1)) * ‖c - y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
        nlinarith [norm_nonneg (c - y)]
  · apply inTri_of_bary hO
    · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) ha; linarith
    · have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hb; linarith
    · nlinarith

section Count
variable {D : Type} [Fintype D] {T : DartMap D}

/-- the three corners of the face of `d` -/
def Pd (p : T.Vert → ℂ) (d : D) : ℂ := p (T.src d)
def Qd (p : T.Vert → ℂ) (d : D) : ℂ := p (T.src (T.φ d))
def Rd (p : T.Vert → ℂ) (d : D) : ℂ := p (T.src (T.φ (T.φ d)))

/-- triangle membership only depends on the face -/
lemma inTri_face (hT : T.IsTriangulation) (p : T.Vert → ℂ) (d e : D) (he : T.face e = T.face d)
    (q : ℂ) : inTri (Pd p e) (Qd p e) (Rd p e) q ↔ inTri (Pd p d) (Qd p d) (Rd p d) q := by
  rcases face_darts T hT d e he with rfl | rfl | rfl
  · rfl
  · unfold Pd Qd Rd; simp only [phi3 T hT]; exact (inTri_rot _ _ _ _).symm
  · unfold Pd Qd Rd; simp only [phi3 T hT]; exact inTri_rot _ _ _ _

theorem tri_disjoint (hT : T.IsTriangulation) (o : T.Face) (p : T.Vert → ℂ)
    (hne : ∀ d, p (T.src d) ≠ p (T.dst d))
    (hccw : ∀ d, T.face d ≠ o → 0 < cross (Qd p d - Pd p d) (Rd p d - Pd p d))
    (hcw : ∀ d, T.face d = o → cross (Qd p d - Pd p d) (Rd p d - Pd p d) < 0)
    (d d' : D) (hd : T.face d ≠ o) (hd' : T.face d' ≠ o) (hdd : T.face d ≠ T.face d') (y : ℂ)
    (hy : inTri (Pd p d) (Qd p d) (Rd p d) y) (hy' : inTri (Pd p d') (Qd p d') (Rd p d') y) : False := by
  -- a generic point in both open triangles
  have hopen : IsOpen {z | inTri (Pd p d) (Qd p d) (Rd p d) z ∧ inTri (Pd p d') (Qd p d') (Rd p d') z} :=
    (isOpen_inTri _ _ _).and (isOpen_inTri _ _ _)
  obtain ⟨q, ⟨hq1, hq2⟩, hqY, hqL⟩ := exists_generic hopen ⟨y, hy, hy'⟩
    (univ.image (fun v => (p v).im)) (univ.image (fun x => (p (T.src x), p (T.dst x))))
    (by intro l hl; obtain ⟨x, -, rfl⟩ := mem_image.1 hl; exact hne x)
  have hgY : ∀ v, (p v).im ≠ q.im := fun v h => hqY _ (mem_image.2 ⟨v, mem_univ _, rfl⟩) h.symm
  have hgL : ∀ x, cross (p (T.dst x) - p (T.src x)) (q - p (T.src x)) ≠ 0 :=
    fun x => hqL _ (mem_image.2 ⟨x, mem_univ _, rfl⟩)
  -- face sums of crossings
  set g : D → ℤ := fun x => crs (p (T.src x)) (p (T.dst x)) q with hg
  have hdst : ∀ x, T.dst x = T.src (T.φ x) := fun x => (src_phi T x).symm
  have hdst2 : ∀ x, T.dst (T.φ (T.φ x)) = T.src x := fun x => by rw [← src_phi, phi3 T hT]
  have hface : ∀ e, g e + g (T.φ e) + g (T.φ (T.φ e)) =
      if T.face e = o then -(if inTri (Pd p e) (Rd p e) (Qd p e) q then 1 else 0)
      else (if inTri (Pd p e) (Qd p e) (Rd p e) q then 1 else 0) := by
    intro e
    have hc0 := hgL e; have hc1 := hgL (T.φ e); have hc2 := hgL (T.φ (T.φ e))
    rw [hdst] at hc0 hc1; rw [hdst2] at hc2
    have eq3 : g e + g (T.φ e) + g (T.φ (T.φ e)) =
        crs (Pd p e) (Qd p e) q + crs (Qd p e) (Rd p e) q + crs (Rd p e) (Pd p e) q := by
      simp only [hg]
      rw [hdst e, hdst (T.φ e), hdst2 e] <;> rfl
    rw [eq3]
    by_cases ho : T.face e = o
    · rw [if_pos ho]
      exact crs_triangle_cw _ _ _ q (hcw e ho) (hgY _) (hgY _) (hgY _) hc0 hc1 hc2
    · rw [if_neg ho]
      exact crs_triangle _ _ _ q (hccw e ho) (hgY _) (hgY _) (hgY _) hc0 hc1 hc2
  -- total is zero
  have htot : ∑ x, g x = 0 := by
    have h := Equiv.sum_comp T.α g
    have hα : ∀ x, g (T.α x) = - g x := by
      intro x; simp only [hg]
      have : T.src (T.α x) = T.dst x := rfl
      have h2 : T.dst (T.α x) = T.src x := by simp [dst_def, T.α_sq]
      rw [this, h2, crs_swap]
    simp only [hα, sum_neg_distrib] at h
    linarith
  -- by faces
  have hbyface : ∑ x, g x = ∑ f : T.Face, (g (rep T f) + g (T.φ (rep T f)) + g (T.φ (T.φ (rep T f)))) := by
    rw [← Finset.sum_fiberwise univ T.face g]
    refine sum_congr rfl fun f _ => ?_
    set e := rep T f
    have hfe : T.face e = f := face_rep T f
    have hset : univ.filter (fun x => T.face x = f) = {e, T.φ e, T.φ (T.φ e)} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [← hfe]; exact face_eq_iff T hT e x
    rw [hset, sum_insert (by simp [Ne.symm (phi_ne T hT e), Ne.symm (phi_phi_ne T hT e)]),
      sum_pair (Ne.symm (phi_ne T hT (T.φ e))), ← add_assoc]
  rw [hbyface] at htot
  simp only [hface] at htot
  -- isolate the outer face
  rw [← sum_erase_add _ _ (mem_univ o)] at htot
  set ind : T.Face → ℤ := fun f => if inTri (Pd p (rep T f)) (Qd p (rep T f)) (Rd p (rep T f)) q then 1 else 0
    with hind
  have hrest : ∑ f ∈ univ.erase o, (if T.face (rep T f) = o then -(if inTri (Pd p (rep T f)) (Rd p (rep T f)) (Qd p (rep T f)) q then 1 else 0)
      else (if inTri (Pd p (rep T f)) (Qd p (rep T f)) (Rd p (rep T f)) q then 1 else 0)) = ∑ f ∈ univ.erase o, ind f := by
    refine sum_congr rfl fun f hf => ?_
    rw [face_rep, if_neg (ne_of_mem_erase hf)]
  rw [hrest, face_rep, if_pos rfl] at htot
  have hle1 : ∑ f ∈ univ.erase o, ind f ≤ 1 := by
    have : (if inTri (Pd p (rep T o)) (Rd p (rep T o)) (Qd p (rep T o)) q then (1 : ℤ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith
  have hge2 : 2 ≤ ∑ f ∈ univ.erase o, ind f := by
    have hsub : ({T.face d, T.face d'} : Finset T.Face) ⊆ univ.erase o := by
      intro f hf; simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact mem_erase.2 ⟨hd, mem_univ _⟩
      · exact mem_erase.2 ⟨hd', mem_univ _⟩
    have h1 : ind (T.face d) = 1 := by
      simp only [hind]; rw [if_pos]
      exact (inTri_face hT p d (rep T (T.face d)) (face_rep T _) q).2 hq1
    have h2 : ind (T.face d') = 1 := by
      simp only [hind]; rw [if_pos]
      exact (inTri_face hT p d' (rep T (T.face d')) (face_rep T _) q).2 hq2
    have hnn : ∀ f ∈ univ.erase o, f ∉ ({T.face d, T.face d'} : Finset T.Face) → 0 ≤ ind f := by
      intro f _ _; simp only [hind]; split_ifs <;> norm_num
    have := sum_le_sum_of_subset_of_nonneg hsub hnn
    rw [sum_pair hdd, h1, h2] at this
    linarith
  linarith

end Count
end CirclePack


-- ===== part L7 =====

/-! ## Circle packing, part L7: disks of inner vertices -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

section Disks
variable {D : Type} [Fintype D] {T : DartMap D}

/-- the hypotheses of the final geometric step -/
structure Layout (T : DartMap D) (o : T.Face) where
  r : T.Vert → ℝ
  p : T.Vert → ℂ
  ψ : D → ℝ
  θ : D → ℝ
  hr : ∀ v, 0 < r v
  hp : ∀ d, p (T.dst d) - p (T.src d) = zz T r ψ d
  h1 : ∀ d, ∃ k : ℤ, ψ (T.α d) = ψ d + Real.pi + 2 * Real.pi * k
  h2 : ∀ d, ∃ k : ℤ, ψ (T.φ d) = ψ d + Real.pi - θ (T.φ d) + 2 * Real.pi * k
  hccw : ∀ d, T.face d ≠ o → 0 < cross (Qd p d - Pd p d) (Rd p d - Pd p d)
  hcw : ∀ d, T.face d = o → cross (Qd p d - Pd p d) (Rd p d - Pd p d) < 0
  hθ : ∀ d, (∀ x, T.src x = T.src d → T.face x ≠ o) → 0 < θ d ∧ θ d < Real.pi
  hsum : ∀ d, (∀ x, T.src x = T.src d → T.face x ≠ o) →
    ∑ x ∈ univ.filter (fun x => T.src x = T.src d), θ x = 2 * Real.pi

variable {o : T.Face} (L : Layout T o)

/-- inner vertex -/
def inn (o : T.Face) (v : T.Vert) : Prop := ∀ x, T.src x = v → T.face x ≠ o

lemma L_edge (d : D) : ‖L.p (T.dst d) - L.p (T.src d)‖ = L.r (T.src d) + L.r (T.dst d) := by
  rw [L.hp, zz_norm L.hr]

lemma L_ne (d : D) : L.p (T.src d) ≠ L.p (T.dst d) := by
  intro h
  have := L_edge L d
  rw [h, sub_self, norm_zero] at this
  have := L.hr (T.src d); have := L.hr (T.dst d); linarith

lemma L_cover (hT : T.IsTriangulation) (v : T.Vert) (hv : inn o v) (y : ℂ)
    (hy : ‖y - L.p v‖ ≤ L.r v) :
    ∃ d, T.src d = v ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      y = Pd L.p d + b • (Qd L.p d - Pd L.p d) + a • (Rd L.p d - Pd L.p d) := by
  obtain ⟨e0, rfl⟩ : ∃ e0, T.src e0 = v := by
    induction v using Quotient.ind with | _ d => exact ⟨d, rfl⟩
  obtain ⟨d, hd, a, b, ha, hb, hab, hy'⟩ := cover_inner hT L.r L.hr L.p L.hp L.h1 L.h2 e0
    (fun x hx => L.hθ x (fun z hz => hv z (hz.trans hx)))
    (L.hsum e0 (fun z hz => hv z hz)) y hy
  refine ⟨d, hd, a, b, ha, hb, hab, ?_⟩
  unfold Pd Qd Rd
  simp only [Complex.real_smul] at hy' ⊢
  linear_combination hy'

lemma vert_of_face (hT : T.IsTriangulation) (d x : D) (hx : T.face x = T.face d) :
    T.src x = T.src d ∨ T.src x = T.src (T.φ d) ∨ T.src x = T.src (T.φ (T.φ d)) := by
  rcases face_darts T hT d x hx with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- no point of the open disk of an inner vertex lies in an open triangle not at that vertex -/
lemma factV' (hT : T.IsTriangulation) (v : T.Vert) (hv : inn o v) (d : D) (hdo : T.face d ≠ o)
    (hvd : v ≠ T.src d ∧ v ≠ T.src (T.φ d) ∧ v ≠ T.src (T.φ (T.φ d))) (z : ℂ)
    (hz : ‖z - L.p v‖ < L.r v) (hzT : inTri (Pd L.p d) (Qd L.p d) (Rd L.p d) z) : False := by
  have hopen : IsOpen {w : ℂ | ‖w - L.p v‖ < L.r v ∧ inTri (Pd L.p d) (Qd L.p d) (Rd L.p d) w} :=
    (isOpen_ball' _ _).and (isOpen_inTri _ _ _)
  obtain ⟨q, ⟨hq1, hq2⟩, hqY, hqL⟩ := exists_generic hopen ⟨z, hz, hzT⟩
    (univ.image (fun v => (L.p v).im)) (univ.image (fun x => (L.p (T.src x), L.p (T.dst x))))
    (by intro l hl; obtain ⟨x, -, rfl⟩ := mem_image.1 hl; exact L_ne L x)
  have hgL : ∀ x, cross (L.p (T.dst x) - L.p (T.src x)) (q - L.p (T.src x)) ≠ 0 :=
    fun x => hqL _ (mem_image.2 ⟨x, mem_univ _, rfl⟩)
  obtain ⟨d', hd', a, b, ha, hb, hab, hq⟩ := L_cover L hT v hv q hq1.le
  have hd'o : T.face d' ≠ o := hv d' hd'
  have hO := L.hccw d' hd'o
  have hin : inTri (Pd L.p d') (Qd L.p d') (Rd L.p d') q := by
    rw [hq]
    have hdst : ∀ x, T.dst x = T.src (T.φ x) := fun x => (src_phi T x).symm
    have hdst2 : T.dst (T.φ (T.φ d')) = T.src d' := by rw [← src_phi, phi3 T hT]
    apply inTri_of_bary_generic hO hb ha (by linarith)
    · rw [← hq]; have := hgL d'; rw [hdst] at this; exact this
    · rw [← hq]; have := hgL (T.φ d'); rw [hdst] at this; exact this
    · rw [← hq]; have := hgL (T.φ (T.φ d')); rw [hdst2] at this; exact this
  by_cases hff : T.face d = T.face d'
  · rcases vert_of_face hT d d' hff.symm with h | h | h
    · exact hvd.1 (hd'.symm.trans h)
    · exact hvd.2.1 (hd'.symm.trans h)
    · exact hvd.2.2 (hd'.symm.trans h)
  · exact tri_disjoint hT o L.p (L_ne L) L.hccw L.hcw d d' hdo hd'o hff q hq2 hin

/-- no point of the open disk of an inner vertex lies in a closed triangle not at that vertex -/
lemma factV (hT : T.IsTriangulation) (v : T.Vert) (hv : inn o v) (d : D) (hdo : T.face d ≠ o)
    (hvd : v ≠ T.src d ∧ v ≠ T.src (T.φ d) ∧ v ≠ T.src (T.φ (T.φ d))) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hz : ‖(Pd L.p d + b • (Qd L.p d - Pd L.p d) + a • (Rd L.p d - Pd L.p d)) - L.p v‖ < L.r v) :
    False := by
  obtain ⟨z, hz1, hz2⟩ := near_inTri (L.hccw d hdo) hb ha (by linarith)
    (Wo := {w : ℂ | ‖w - L.p v‖ < L.r v}) (isOpen_ball' _ _) hz
  exact factV' L hT v hv d hdo hvd z hz1 hz2

lemma not_vert_of_nonadj (hT : T.IsTriangulation) (u v : T.Vert) (huv : u ≠ v)
    (hna : ¬ T.graph.Adj u v) (d : D) (hd : T.src d = u) :
    v ≠ T.src d ∧ v ≠ T.src (T.φ d) ∧ v ≠ T.src (T.φ (T.φ d)) := by
  refine ⟨by rw [hd]; exact huv.symm, ?_, ?_⟩
  · intro h; apply hna; refine ⟨huv, d, hd, ?_⟩; rw [h, src_phi]
  · intro h; apply hna; refine ⟨huv, T.α (T.φ (T.φ d)), ?_, ?_⟩
    · show T.src (T.α (T.φ (T.φ d))) = u
      rw [show T.src (T.α (T.φ (T.φ d))) = T.dst (T.φ (T.φ d)) from rfl, ← src_phi, phi3 T hT, hd]
    · rw [dst_def, T.α_sq, h]

lemma adj_dist (u v : T.Vert) (h : T.graph.Adj u v) : ‖L.p u - L.p v‖ = L.r u + L.r v := by
  obtain ⟨-, d, hd1, hd2⟩ := h
  rw [← hd1, ← hd2, norm_sub_rev, L_edge]

/-- Claim 1: open disks of distinct inner vertices are disjoint -/
theorem disks_disjoint (hT : T.IsTriangulation) (u v : T.Vert) (hu : inn o u) (hv : inn o v)
    (huv : u ≠ v) : L.r u + L.r v ≤ ‖L.p u - L.p v‖ := by
  by_cases hadj : T.graph.Adj u v
  · rw [adj_dist L u v hadj]
  by_contra hlt
  push Not at hlt
  have hru := L.hr u; have hrv := L.hr v
  have hsR : L.r u + L.r v ≠ 0 := by positivity
  set s := L.r u / (L.r u + L.r v) with hs
  set z := L.p u + (s : ℂ) * (L.p v - L.p u) with hz
  have hzu : ‖z - L.p u‖ < L.r u := by
    rw [hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_sub_rev]
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hzv : ‖z - L.p v‖ < L.r v := by
    have : z - L.p v = ((1 - s : ℝ) : ℂ) * (L.p u - L.p v) := by rw [hz]; push_cast; ring
    have hs1 : 0 ≤ 1 - s := by
      rw [hs, sub_nonneg, div_le_one (by positivity)]; linarith
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1]
    have : 1 - s = L.r v / (L.r u + L.r v) := by rw [hs]; field_simp; ring
    rw [this, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨d, hd, a, b, ha, hb, hab, hzd⟩ := L_cover L hT u hu z hzu.le
  apply factV L hT v hv d (hu d hd) (not_vert_of_nonadj hT u v huv hadj d hd) ha hb hab
  rw [← hzd]; exact hzv

/-- the edge case of Claim 2 -/
lemma edge_case (hT : T.IsTriangulation) (u v : T.Vert) (hv : inn o v) (d : D) (hdo : T.face d ≠ o)
    (hvd : v ≠ T.src d ∧ v ≠ T.src (T.φ d) ∧ v ≠ T.src (T.φ (T.φ d)))
    (hdu : T.src d = u) (X : ℂ) (rX : ℝ) (hrX : 0 < rX) (hXd : X = Qd L.p d ∨ X = Rd L.p d)
    (hXu : ‖X - L.p u‖ = L.r u + rX)
    (heq : ‖L.p u - L.p v‖ = L.r u + L.r v) (t : ℝ) (ht0 : 0 ≤ t)
    (hty : L.p u + (L.r u / (L.r u + L.r v) : ℝ) • (L.p v - L.p u) = L.p u + t • (X - L.p u)) :
    False := by
  have hru := L.hr u; have hrv := L.hr v
  have hsR : L.r u + L.r v ≠ 0 := by positivity
  set e : ℂ := ((1 / (L.r u + L.r v) : ℝ) : ℂ) * (L.p v - L.p u) with he
  have hsC : ((L.r u : ℂ) + (L.r v : ℂ)) ≠ 0 := by exact_mod_cast hsR
  have hpv : L.p v = L.p u + ((L.r u + L.r v : ℝ) : ℂ) * e := by
    rw [he]; push_cast; field_simp; ring
  have hen : ‖e‖ = 1 := by
    rw [he, norm_mul, Complex.norm_real, norm_sub_rev, heq, Real.norm_of_nonneg (by positivity)]
    field_simp
  -- t (X - pu) = ru e, so X - pu = (ru + rX) e
  have h1 : t • (X - L.p u) = ((L.r u : ℝ) : ℂ) * e := by
    have := hty
    rw [add_right_inj] at this
    rw [← this, he]; simp only [Complex.real_smul]; push_cast; field_simp
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h, zero_smul] at h1
      have := congrArg norm h1
      rw [norm_zero, norm_mul, Complex.norm_real, hen, Real.norm_of_nonneg hru.le] at this
      linarith
    · exact h
  have htX : t * (L.r u + rX) = L.r u := by
    have := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg ht0, hXu, norm_mul, Complex.norm_real, hen,
      Real.norm_of_nonneg hru.le, mul_one] at this
    exact this
  have hXe : X - L.p u = ((L.r u + rX : ℝ) : ℂ) * e := by
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have : X - L.p u = ((1 / t : ℝ) : ℂ) * (((L.r u : ℝ) : ℂ) * e) := by
      rw [← h1]; simp only [Complex.real_smul]; push_cast; field_simp
    rw [this]
    have htne : t ≠ 0 := htpos.ne'
    have : (1 / t : ℝ) * L.r u = L.r u + rX := by
      field_simp; linarith
    rw [← mul_assoc]; congr 1; exact_mod_cast this
  -- the point z on the segment [pu, X], inside the open disk of v
  set s := min rX (L.r v) / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsX : s ≤ rX := by rw [hs]; linarith [min_le_left rX (L.r v)]
  have hsv : s < L.r v := by rw [hs]; linarith [min_le_right rX (L.r v)]
  set β := (L.r u + s) / (L.r u + rX) with hβ
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by positivity)]; linarith
  have hβ0 : 0 ≤ β := by positivity
  have hz : ‖(L.p u + β • (X - L.p u)) - L.p v‖ < L.r v := by
    rw [hXe, hpv]
    have : L.p u + β • (((L.r u + rX : ℝ) : ℂ) * e) - (L.p u + ((L.r u + L.r v : ℝ) : ℂ) * e) =
        ((s - L.r v : ℝ) : ℂ) * e := by
      have hRX : ((L.r u : ℂ) + (rX : ℂ)) ≠ 0 := by norm_cast; positivity
      rw [hβ]; simp only [Complex.real_smul]; push_cast; field_simp; ring
    rw [this, norm_mul, Complex.norm_real, hen, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  rcases hXd with hX | hX
  · apply factV L hT v hv d hdo hvd (a := 0) (b := β) le_rfl hβ0 (by linarith)
    have e : Pd L.p d + β • (Qd L.p d - Pd L.p d) + (0 : ℝ) • (Rd L.p d - Pd L.p d) =
        L.p u + β • (X - L.p u) := by
      rw [zero_smul, add_zero, hX]; unfold Pd; rw [hdu]
    rw [e]; exact hz
  · apply factV L hT v hv d hdo hvd (a := β) (b := 0) hβ0 le_rfl (by linarith)
    have e : Pd L.p d + (0 : ℝ) • (Qd L.p d - Pd L.p d) + β • (Rd L.p d - Pd L.p d) =
        L.p u + β • (X - L.p u) := by
      rw [zero_smul, add_zero, hX]; unfold Pd; rw [hdu]
    rw [e]; exact hz

/-- Claim 2: closed disks of non-adjacent inner vertices are disjoint -/
theorem disks_nontangent (hT : T.IsTriangulation) (u v : T.Vert) (hu : inn o u) (hv : inn o v)
    (huv : u ≠ v) (hna : ¬ T.graph.Adj u v) : ‖L.p u - L.p v‖ ≠ L.r u + L.r v := by
  intro heq
  have hru := L.hr u; have hrv := L.hr v
  have hsR : L.r u + L.r v ≠ 0 := by positivity
  set s := L.r u / (L.r u + L.r v) with hs
  set y := L.p u + s • (L.p v - L.p u) with hy
  have hyu : ‖y - L.p u‖ = L.r u := by
    rw [hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, heq,
      hs]; field_simp
  obtain ⟨d, hd, a, b, ha, hb, hab, hyd⟩ := L_cover L hT u hu y hyu.le
  have hdo := hu d hd
  have hvd := not_vert_of_nonadj hT u v huv hna d hd
  have hP : Pd L.p d = L.p u := by unfold Pd; rw [hd]
  have hQu : ‖Qd L.p d - L.p u‖ = L.r u + L.r (T.src (T.φ d)) := by
    have := L_edge L d; unfold Qd; rw [src_phi, ← hd]; exact this
  have hRu : ‖Rd L.p d - L.p u‖ = L.r u + L.r (T.src (T.φ (T.φ d))) := by
    have := L_edge L (T.α (T.φ (T.φ d)))
    have e1 : T.src (T.α (T.φ (T.φ d))) = T.src d := by
      rw [show T.src (T.α (T.φ (T.φ d))) = T.dst (T.φ (T.φ d)) from rfl, ← src_phi, phi3 T hT]
    have e2 : T.dst (T.α (T.φ (T.φ d))) = T.src (T.φ (T.φ d)) := by rw [dst_def, T.α_sq]
    rw [e1, e2, hd] at this; unfold Rd; exact this
  have hQR : ‖Rd L.p d - Qd L.p d‖ = L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d))) := by
    have := L_edge L (T.φ d); unfold Qd Rd; rw [← src_phi T (T.φ d)] at this; exact this
  rw [hP] at hyd
  have hrQ := L.hr (T.src (T.φ d)); have hrR := L.hr (T.src (T.φ (T.φ d)))
  -- case analysis on the position of y in the triangle
  by_cases hA : 0 < a ∧ 0 < b ∧ a + b < 1
  · -- y in the open triangle
    have hin : inTri (Pd L.p d) (Qd L.p d) (Rd L.p d) y := by
      rw [hyd, ← hP]; exact inTri_of_bary (L.hccw d hdo) hA.2.1 hA.1 (by linarith)
    have hopen : IsOpen {w | inTri (Pd L.p d) (Qd L.p d) (Rd L.p d) w} := isOpen_inTri _ _ _
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hin
    set t := min ε (L.r v) / 2 with ht
    have ht0 : 0 < t := by positivity
    set z := y + ((t / (L.r u + L.r v) : ℝ) : ℂ) * (L.p v - L.p u) with hz
    have hzy : ‖z - y‖ = t := by
      rw [hz, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_sub_rev, heq,
        Real.norm_of_nonneg (by positivity)]; field_simp
    have hzin : inTri (Pd L.p d) (Qd L.p d) (Rd L.p d) z := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm, hzy]
      rw [ht]; linarith [min_le_left ε (L.r v)]
    apply factV' L hT v hv d hdo hvd z _ hzin
    have : z - L.p v = (((L.r v - t) / (L.r u + L.r v) : ℝ) : ℂ) * (L.p u - L.p v) := by
      have hsC : ((L.r u : ℂ) + (L.r v : ℂ)) ≠ 0 := by exact_mod_cast hsR
      rw [hz, hy, hs]; simp only [Complex.real_smul]; push_cast; field_simp; ring
    rw [this, norm_mul, Complex.norm_real, heq, Real.norm_of_nonneg]
    · rw [div_mul_cancel₀ _ (by positivity)]; linarith
    · apply div_nonneg _ (by positivity); rw [ht]; linarith [min_le_right ε (L.r v)]
  · -- y on an edge of the triangle: reduce to an edge from u
    have hedge : (∃ t : ℝ, 0 ≤ t ∧ y = L.p u + t • (Qd L.p d - L.p u)) ∨
        (∃ t : ℝ, 0 ≤ t ∧ y = L.p u + t • (Rd L.p d - L.p u)) := by
      push Not at hA
      by_cases ha0 : a = 0
      · left; exact ⟨b, hb, by rw [hyd, ha0, zero_smul, add_zero]⟩
      by_cases hb0 : b = 0
      · right; exact ⟨a, ha, by rw [hyd, hb0, zero_smul, add_zero]⟩
      have hab1 : a + b = 1 := by
        have := hA (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)); linarith
      -- y on the segment QR, inside one of the two closed disks
      have hyQR : y = Qd L.p d + a • (Rd L.p d - Qd L.p d) := by
        rw [hyd, show b = 1 - a by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
      have hyQ : ‖y - Qd L.p d‖ = a * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d)))) := by
        rw [hyQR, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha, hQR]
      have hyR : ‖y - Rd L.p d‖ = b * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d)))) := by
        have : y - Rd L.p d = b • (Qd L.p d - Rd L.p d) := by
          rw [hyQR, show a = 1 - b by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
        rw [this, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev, hQR]
      rcases le_total (a * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d))))) (L.r (T.src (T.φ d))) with h | h
      · left
        have hsum : dist (L.p u) y + dist y (Qd L.p d) = dist (L.p u) (Qd L.p d) := by
          have e1 : dist (L.p u) y = L.r u := by rw [dist_comm, dist_eq_norm, hyu]
          have e2 : dist y (Qd L.p d) = a * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d)))) := by
            rw [dist_eq_norm, hyQ]
          have e3 : dist (L.p u) (Qd L.p d) = L.r u + L.r (T.src (T.φ d)) := by
            rw [dist_comm, dist_eq_norm, hQu]
          have tri := dist_triangle (L.p u) y (Qd L.p d)
          rw [e1, e2, e3] at tri ⊢
          linarith
        obtain ⟨t, ⟨ht0, -⟩, htd⟩ := (dist_add_dist_eq_iff.1 hsum)
        refine ⟨t, ht0, ?_⟩
        rw [← htd, AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add, add_comm]
      · right
        have hb' : b * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d)))) ≤ L.r (T.src (T.φ (T.φ d))) := by
          rw [show b = 1 - a by linarith]; nlinarith
        have hsum : dist (L.p u) y + dist y (Rd L.p d) = dist (L.p u) (Rd L.p d) := by
          have e1 : dist (L.p u) y = L.r u := by rw [dist_comm, dist_eq_norm, hyu]
          have e2 : dist y (Rd L.p d) = b * (L.r (T.src (T.φ d)) + L.r (T.src (T.φ (T.φ d)))) := by
            rw [dist_eq_norm, hyR]
          have e3 : dist (L.p u) (Rd L.p d) = L.r u + L.r (T.src (T.φ (T.φ d))) := by
            rw [dist_comm, dist_eq_norm, hRu]
          have tri := dist_triangle (L.p u) y (Rd L.p d)
          rw [e1, e2, e3] at tri ⊢
          linarith
        obtain ⟨t, ⟨ht0, -⟩, htd⟩ := (dist_add_dist_eq_iff.1 hsum)
        refine ⟨t, ht0, ?_⟩
        rw [← htd, AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add, add_comm]
    rcases hedge with ⟨t, ht0, hty⟩ | ⟨t, ht0, hty⟩
    · exact edge_case L hT u v hv d hdo hvd hd _ _ hrQ (Or.inl rfl) hQu heq t ht0 (hy ▸ hty)
    · exact edge_case L hT u v hv d hdo hvd hd _ _ hrR (Or.inr rfl) hRu heq t ht0 (hy ▸ hty)

end Disks
end CirclePack


-- ===== part S1 =====

/-! ## Circle packing, part S1: face counts of vertex subsets of a triangulation

For a vertex set `W ≠ univ` with `|W| ≥ 3`, at most `2|W| - 5` faces have all three
vertices in `W`.  Proof: faces are grouped into regions (connected through edges that leave `W`);
the cycle space of the `W`-edges injects into region functions modulo constants (genus 0), and
the boundary of every region carries at least three `W`-darts.
-/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Regions
variable {D : Type} [Fintype D] (T : DartMap D) (W : Finset T.Vert)

/-- a dart with both ends in `W` -/
def isW (d : D) : Prop := T.src d ∈ W ∧ T.dst d ∈ W

lemma isW_alpha (d : D) : isW T W (T.α d) ↔ isW T W d := by
  unfold isW; simp [dst_def, T.α_sq, and_comm]

/-- faces sharing an edge that leaves `W` -/
def regG : SimpleGraph T.Face where
  Adj f g := f ≠ g ∧ ∃ d, ¬ isW T W d ∧ T.face d = f ∧ T.face (T.α d) = g
  symm := ⟨by
    rintro f g ⟨hne, d, hd, h1, h2⟩
    exact ⟨hne.symm, T.α d, by rwa [isW_alpha], h2, by rw [T.α_sq]; exact h1⟩⟩
  loopless := ⟨fun f h => h.1 rfl⟩

lemma regG_step (d : D) (hd : ¬ isW T W d) :
    (regG T W).Reachable (T.face d) (T.face (T.α d)) := by
  by_cases h : T.face d = T.face (T.α d)
  · rw [h]
  · exact (show (regG T W).Adj (T.face d) (T.face (T.α d)) from ⟨h, d, hd, rfl, rfl⟩).reachable

/-- a function constant across non-`W` edges is constant on regions -/
lemma const_on_reach (g : T.Face → ℝ) (hg : ∀ d, ¬ isW T W d → g (T.face d) = g (T.face (T.α d)))
    {f f' : T.Face} (h : (regG T W).Reachable f f') : g f = g f' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨-, d, hd, h1, h2⟩ := hadj
    rw [← ih, ← h1, ← h2]; exact hg d hd

/-- the `W`-cycles -/
def Zs : Submodule ℝ (D → ℝ) where
  carrier := {z | (∀ d, z (T.α d) = - z d) ∧ (∀ d, ¬ isW T W d → z d = 0) ∧
    (∀ v, ∑ d ∈ univ.filter (fun d => T.src d = v), z d = 0)}
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨fun d => by simp [ha1 d, hb1 d]; ring, fun d hd => by simp [ha2 d hd, hb2 d hd],
      fun v => by simp [sum_add_distrib, ha3 v, hb3 v]⟩
  zero_mem' := ⟨fun d => by simp, fun d _ => rfl, fun v => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3⟩
    refine ⟨fun d => by simp [ha1 d], fun d hd => by simp [ha2 d hd],
      fun v => by simp [← mul_sum, ha3 v]⟩

/-- region functions to cochains -/
noncomputable def regMap : ((regG T W).ConnectedComponent → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun h d := h ((regG T W).connectedComponentMk (T.face d)) -
    h ((regG T W).connectedComponentMk (T.face (T.α d)))
  map_add' a b := by funext d; simp; ring
  map_smul' c a := by funext d; simp; ring

lemma Zs_le_range (hg : T.IsGenusZero) : Zs T W ≤ LinearMap.range (regMap T W) := by
  rintro z ⟨hz1, hz2, hz3⟩
  obtain ⟨g, hg'⟩ := exists_face_potential T hg z hz1 hz3
  have hconst : ∀ d, ¬ isW T W d → g (T.face d) = g (T.face (T.α d)) := by
    intro d hd; have := hg' d; rw [hz2 d hd] at this; linarith
  refine ⟨fun κ => g (Quot.out κ), ?_⟩
  funext d
  show g (Quot.out ((regG T W).connectedComponentMk (T.face d))) -
    g (Quot.out ((regG T W).connectedComponentMk (T.face (T.α d)))) = z d
  have e1 : g (Quot.out ((regG T W).connectedComponentMk (T.face d))) = g (T.face d) := by
    apply const_on_reach T W g hconst
    exact SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  have e2 : g (Quot.out ((regG T W).connectedComponentMk (T.face (T.α d)))) = g (T.face (T.α d)) := by
    apply const_on_reach T W g hconst
    exact SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  rw [e1, e2, hg' d]

lemma finrank_Zs_le (hg : T.IsGenusZero) :
    Module.finrank ℝ (Zs T W) + 1 ≤ Fintype.card (regG T W).ConnectedComponent := by
  have h1 := Submodule.finrank_mono (Zs_le_range T W hg)
  have h2 := LinearMap.finrank_range_add_finrank_ker (regMap T W)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have hk : 1 ≤ Module.finrank ℝ (LinearMap.ker (regMap T W)) := by
    have hmem : (fun _ => (1 : ℝ)) ∈ LinearMap.ker (regMap T W) := by
      rw [LinearMap.mem_ker]; funext d; show (1 : ℝ) - 1 = 0; ring
    obtain ⟨d⟩ := hg.1.1
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨fun _ => (1 : ℝ), hmem⟩, fun h => ?_⟩
    have h0 := congrArg (fun x : LinearMap.ker (regMap T W) =>
      (x : (regG T W).ConnectedComponent → ℝ) ((regG T W).connectedComponentMk (T.face d))) h
    simp at h0
  omega

end Regions
end CirclePack


-- ===== part S2 =====

/-! ## Circle packing, part S2: lower bound for the cycle space, region boundaries -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Lower
variable {D : Type} [Fintype D] (T : DartMap D) (W : Finset T.Vert)

/-- one dart per `W`-edge -/
noncomputable def Sd : Finset D :=
  univ.filter (fun d => isW T W d ∧ ((Fintype.equivFin D d : ℕ) < Fintype.equivFin D (T.α d)))

lemma Sd_alpha {d : D} (h : d ∈ Sd T W) : T.α d ∉ Sd T W := by
  simp only [Sd, mem_filter, mem_univ, true_and, T.α_sq] at h ⊢
  intro h'; exact absurd h.2 (not_lt.2 h'.2.le)

noncomputable def extS : ((Sd T W) → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun c d := (if h : d ∈ Sd T W then c ⟨d, h⟩ else 0) -
    (if h : T.α d ∈ Sd T W then c ⟨T.α d, h⟩ else 0)
  map_add' a b := by funext d; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r a := by funext d; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma extS_anti (c : (Sd T W) → ℝ) (d : D) : extS T W c (T.α d) = - extS T W c d := by
  simp only [extS, LinearMap.coe_mk, AddHom.coe_mk, T.α_sq]; ring

lemma extS_supp (c : (Sd T W) → ℝ) (d : D) (hd : ¬ isW T W d) : extS T W c d = 0 := by
  have h1 : d ∉ Sd T W := by simp [Sd, hd]
  have h2 : T.α d ∉ Sd T W := by simp [Sd, isW_alpha, hd]
  simp [extS, h1, h2]

lemma extS_inj : Function.Injective (extS T W) := by
  intro a b h
  funext s
  have := congrFun h s.1
  have hs := Sd_alpha T W s.2
  simp only [extS, LinearMap.coe_mk, AddHom.coe_mk, dif_pos s.2, dif_neg hs, sub_zero] at this
  exact this

/-- divergence on `W` minus one vertex -/
noncomputable def divR (w0 : T.Vert) : (D → ℝ) →ₗ[ℝ] ({v // v ∈ W.erase w0} → ℝ) where
  toFun z v := ∑ d ∈ univ.filter (fun d => T.src d = v.1), z d
  map_add' a b := by funext v; simp [sum_add_distrib]
  map_smul' r a := by funext v; simp [mul_sum]

lemma finrank_Zs_ge (w0 : T.Vert) (hw0 : w0 ∈ W) :
    (Sd T W).card ≤ Module.finrank ℝ (Zs T W) + (W.card - 1) := by
  set Ψ := (divR T W w0).comp (extS T W) with hΨ
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have hrange : Module.finrank ℝ (LinearMap.range Ψ) ≤ W.card - 1 := by
    calc Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ ({v // v ∈ W.erase w0} → ℝ) :=
          Submodule.finrank_le _
      _ = W.card - 1 := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_erase_of_mem hw0]
  -- the kernel maps injectively into Zs
  have hker : Module.finrank ℝ (LinearMap.ker Ψ) ≤ Module.finrank ℝ (Zs T W) := by
    have hmap : ∀ c ∈ LinearMap.ker Ψ, extS T W c ∈ Zs T W := by
      intro c hc
      rw [LinearMap.mem_ker] at hc
      refine ⟨extS_anti T W c, extS_supp T W c, fun v => ?_⟩
      by_cases hv : v ∈ W.erase w0
      · have := congrFun hc ⟨v, hv⟩
        simpa [hΨ, divR] using this
      · by_cases hvW : v ∈ W
        · -- v = w0: total divergence vanishes
          have hvw : v = w0 := by
            by_contra hne; exact hv (mem_erase.2 ⟨hne, hvW⟩)
          have htot : ∑ u, ∑ d ∈ univ.filter (fun d => T.src d = u), extS T W c d = 0 := by
            rw [Finset.sum_fiberwise univ T.src]
            have h := Equiv.sum_comp T.α (extS T W c)
            simp only [extS_anti, sum_neg_distrib] at h
            linarith
          rw [← sum_erase_add _ _ (mem_univ v)] at htot
          have hrest : ∑ u ∈ univ.erase v, ∑ d ∈ univ.filter (fun d => T.src d = u), extS T W c d = 0 := by
            refine sum_eq_zero fun u hu => ?_
            have huv : u ≠ v := ne_of_mem_erase hu
            by_cases huW : u ∈ W
            · have := congrFun hc ⟨u, mem_erase.2 ⟨by rw [← hvw]; exact huv, huW⟩⟩
              simpa [hΨ, divR] using this
            · refine sum_eq_zero fun d hd => extS_supp T W c d ?_
              intro hdW; exact huW ((mem_filter.1 hd).2 ▸ hdW.1)
          linarith
        · refine sum_eq_zero fun d hd => extS_supp T W c d ?_
          intro hdW; exact hvW ((mem_filter.1 hd).2 ▸ hdW.1)
    let f : LinearMap.ker Ψ →ₗ[ℝ] Zs T W :=
      { toFun := fun c => ⟨extS T W c, hmap c c.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp }
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro a b hab
    apply Subtype.ext
    apply extS_inj T W
    have := congrArg Subtype.val hab
    simpa [f] using this
  omega

/-- `W`-darts come in pairs -/
lemma card_Wdarts : (univ.filter (fun d => isW T W d)).card = 2 * (Sd T W).card := by
  have hsplit := card_filter_add_card_filter_not (s := univ.filter (fun d => isW T W d))
    (fun d => ((Fintype.equivFin D d : ℕ) < Fintype.equivFin D (T.α d)))
  have h1 : (univ.filter (fun d => isW T W d)).filter
      (fun d => ((Fintype.equivFin D d : ℕ) < Fintype.equivFin D (T.α d))) = Sd T W := by
    ext d; simp [Sd]
  have h2 : ((univ.filter (fun d => isW T W d)).filter
      (fun d => ¬ ((Fintype.equivFin D d : ℕ) < Fintype.equivFin D (T.α d)))).card = (Sd T W).card := by
    apply Finset.card_bij (fun d _ => T.α d)
    · intro d hd
      simp only [mem_filter, mem_univ, true_and, not_lt] at hd
      simp only [Sd, mem_filter, mem_univ, true_and, isW_alpha, T.α_sq]
      refine ⟨hd.1, lt_of_le_of_ne hd.2 ?_⟩
      intro h; exact T.α_ne d (Fintype.equivFin D |>.injective (Fin.ext h))
    · intro a _ b _ h; exact T.α.injective h
    · intro b hb
      refine ⟨T.α b, ?_, T.α_sq b⟩
      simp only [Sd, mem_filter, mem_univ, true_and] at hb
      simp only [mem_filter, mem_univ, true_and, isW_alpha, T.α_sq, not_lt]
      exact ⟨hb.1, hb.2.le⟩
  rw [h1, h2] at hsplit
  omega

end Lower
end CirclePack


-- ===== part S3 =====

/-! ## Circle packing, part S3: at most `2|W| - 5` full faces -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Count
variable {D : Type} [Fintype D] (T : DartMap D) (W : Finset T.Vert)

/-- a face function killed by `cobdry` is constant (genus 0, connected) -/
lemma ker_cobdry_const (hg : T.IsGenusZero) (g : T.Face → ℝ)
    (hgk : ∀ d, g (T.face d) = g (T.face (T.α d))) (f f' : T.Face) : g f = g f' := by
  have hker := finrank_ker_cobdry_le_one T hg.1
  have hmem : g ∈ LinearMap.ker (cobdry T) := by
    rw [LinearMap.mem_ker]; apply Subtype.ext; funext d
    show g (T.face d) - g (T.face (T.α d)) = 0
    rw [hgk d]; ring
  have h1k : (fun _ => (1 : ℝ)) ∈ LinearMap.ker (cobdry T) := by
    rw [LinearMap.mem_ker]; apply Subtype.ext; funext d
    show (1 : ℝ) - 1 = 0; ring
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hker
  obtain ⟨a, ha⟩ := hv ⟨_, h1k⟩
  obtain ⟨b, hb⟩ := hv ⟨_, hmem⟩
  have ha' : ∀ x, a * (v : T.Face → ℝ) x = 1 := fun x => by
    have := congrArg (fun w : LinearMap.ker (cobdry T) => (w : T.Face → ℝ) x) ha
    simpa using this
  have hb' : ∀ x, b * (v : T.Face → ℝ) x = g x := fun x => by
    have := congrArg (fun w : LinearMap.ker (cobdry T) => (w : T.Face → ℝ) x) hb
    simpa using this
  have ha0 : a ≠ 0 := by
    intro h0; have := ha' f; rw [h0, zero_mul] at this; norm_num at this
  have hv' : ∀ x, (v : T.Face → ℝ) x = a⁻¹ := fun x => by
    field_simp; linarith [ha' x]
  rw [← hb' f, ← hb' f', hv' f, hv' f']

/-- full faces: all darts are `W`-darts -/
def isFull (f : T.Face) : Prop := ∀ d, T.face d = f → isW T W d

lemma full_isolated {f g : T.Face} (hf : isFull T W f) : ¬ (regG T W).Adj f g := by
  rintro ⟨-, d, hd, h1, -⟩; exact hd (hf d h1)

lemma full_reach {f g : T.Face} (hf : isFull T W f) (h : (regG T W).Reachable f g) : f = g := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (full_isolated T W hf)

lemma full_le_comp (hW : W ≠ univ) :
    (univ.filter (fun f => isFull T W f)).card + 1 ≤ Fintype.card (regG T W).ConnectedComponent := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra h; push Not at h; exact hW (eq_univ_of_forall h)
  obtain ⟨d, hd⟩ : ∃ d, T.src d = v := by
    induction v using Quotient.ind with | _ d => exact ⟨d, rfl⟩
  set comp := (regG T W).connectedComponentMk with hcomp
  have hinj : Set.InjOn comp (univ.filter (fun f => isFull T W f) : Set T.Face) := by
    intro f hf f' _ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf
    exact full_reach T W hf (SimpleGraph.ConnectedComponent.exact h)
  have hmiss : comp (T.face d) ∉ (univ.filter (fun f => isFull T W f)).image comp := by
    intro h
    obtain ⟨f, hf, hfe⟩ := mem_image.1 h
    simp only [mem_filter, mem_univ, true_and] at hf
    have := full_reach T W hf (SimpleGraph.ConnectedComponent.exact hfe)
    have hW' := hf d this.symm
    exact hv (hd ▸ hW'.1)
  have hcard := card_image_of_injOn hinj
  have hsub : insert (comp (T.face d)) ((univ.filter (fun f => isFull T W f)).image comp) ⊆ univ :=
    subset_univ _
  have := card_le_card hsub
  rw [card_insert_of_notMem hmiss, hcard, card_univ] at this
  exact this

/-- every region carries at least three `W`-darts when there are two regions -/
lemma reg_three (hT : T.IsTriangulation) (hR : 2 ≤ Fintype.card (regG T W).ConnectedComponent)
    (κ : (regG T W).ConnectedComponent) :
    3 ≤ (univ.filter (fun d => isW T W d ∧ (regG T W).connectedComponentMk (T.face d) = κ)).card := by
  set comp := (regG T W).connectedComponentMk with hcomp
  set g : T.Face → ℝ := fun f => if comp f = κ then 1 else 0 with hg
  set z : D → ℝ := fun d => g (T.face d) - g (T.face (T.α d)) with hz
  have hzW : ∀ d, z d ≠ 0 → isW T W d := by
    intro d hd; by_contra hW
    apply hd
    have this' : comp (T.face d) = comp (T.face (T.α d)) :=
      SimpleGraph.ConnectedComponent.sound (regG_step T W d hW)
    show g (T.face d) - g (T.face (T.α d)) = 0
    simp only [hg, this']; ring
  have hdiv : ∀ v, ∑ d ∈ univ.filter (fun d => T.src d = v), z d = 0 := by
    intro v
    have := congrFun (bdry_cobdry T g) v
    simpa [bdry, cobdry, hz] using this
  -- z ≠ 0
  obtain ⟨d0, hd0⟩ : ∃ d, z d ≠ 0 := by
    by_contra h; push Not at h
    have hconst := ker_cobdry_const T hT.1 g (fun d => by have := h d; simp only [hz] at this; linarith)
    obtain ⟨f1, hf1⟩ := κ.exists_rep
    have hf1' : comp f1 = κ := hf1
    have hall : ∀ f, comp f = κ := by
      intro f
      have := hconst f f1
      simp only [hg, hf1', if_true] at this
      by_contra hne; rw [if_neg hne] at this; norm_num at this
    have : Fintype.card (regG T W).ConnectedComponent ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      obtain ⟨fa, rfl⟩ := a.exists_rep
      obtain ⟨fb, rfl⟩ := b.exists_rep
      exact (hall fa).trans (hall fb).symm
    omega
  -- two more support darts at the ends of d0
  have hsplit : ∀ x : D, z x ≠ 0 → ∃ y, T.src y = T.src x ∧ y ≠ x ∧ z y ≠ 0 := by
    intro x hx
    have h := hdiv (T.src x)
    have hxmem : x ∈ univ.filter (fun d => T.src d = T.src x) := mem_filter.2 ⟨mem_univ x, rfl⟩
    rw [← sum_erase_add _ _ hxmem] at h
    have hne : ∑ y ∈ (univ.filter (fun d => T.src d = T.src x)).erase x, z y ≠ 0 := by
      intro h0; rw [h0, zero_add] at h; exact hx h
    obtain ⟨y, hy, hyz⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨y, (mem_filter.1 (mem_of_mem_erase hy)).2, ne_of_mem_erase hy, hyz⟩
  have hzα : ∀ x, z (T.α x) = - z x := by intro x; simp only [hz, T.α_sq]; ring
  obtain ⟨d1, hd1s, hd1ne, hd1z⟩ := hsplit d0 hd0
  obtain ⟨d2, hd2s, hd2ne, hd2z⟩ := hsplit (T.α d0) (by rw [hzα]; exact neg_ne_zero.2 hd0)
  have hsd := hT.2.1.1
  have hpar := hT.2.1.2
  -- the three edges are distinct
  have e01 : d1 ≠ T.α d0 := by
    intro h; have := congrArg T.src h; rw [hd1s] at this; exact hsd d0 this
  have e02 : d2 ≠ d0 := by
    intro h; have := congrArg T.src h; rw [hd2s] at this; exact hsd d0 this.symm
  have e12 : d1 ≠ d2 := by
    intro h; have := congrArg T.src h; rw [hd1s, hd2s] at this; exact hsd d0 this
  have e12' : d1 ≠ T.α d2 := by
    intro h
    apply hd1ne
    apply hpar d1 d0 hd1s
    rw [h]; simp only [dst_def, T.α_sq]; exact hd2s
  -- pick the dart of each edge lying in κ
  have hpick : ∀ x, z x ≠ 0 → ∃ e, (e = x ∨ e = T.α x) ∧ isW T W e ∧ comp (T.face e) = κ := by
    intro x hx
    by_cases h1 : comp (T.face x) = κ
    · exact ⟨x, Or.inl rfl, hzW x hx, h1⟩
    · refine ⟨T.α x, Or.inr rfl, (isW_alpha T W x).2 (hzW x hx), ?_⟩
      by_contra h2
      apply hx; simp only [hz, hg, ← hcomp, h1, h2, if_false]; ring
  obtain ⟨a0, ha0, ha0W, ha0κ⟩ := hpick d0 hd0
  obtain ⟨a1, ha1, ha1W, ha1κ⟩ := hpick d1 hd1z
  obtain ⟨a2, ha2, ha2W, ha2κ⟩ := hpick d2 hd2z
  have n01 : a0 ≠ a1 := by
    rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl
    · exact Ne.symm hd1ne
    · intro h; apply e01; rw [h, T.α_sq]
    · intro h; exact e01 h.symm
    · intro h; exact hd1ne (T.α.injective h).symm
  have n02 : a0 ≠ a2 := by
    rcases ha0 with rfl | rfl <;> rcases ha2 with rfl | rfl
    · exact Ne.symm e02
    · intro h; apply hd2ne; rw [h, T.α_sq]
    · intro h; exact hd2ne h.symm
    · intro h; exact e02 (T.α.injective h).symm
  have n12 : a1 ≠ a2 := by
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
    · exact e12
    · exact e12'
    · intro h; apply e12'; rw [← h, T.α_sq]
    · intro h; exact e12 (T.α.injective h)
  have hsub : ({a0, a1, a2} : Finset D) ⊆
      univ.filter (fun d => isW T W d ∧ comp (T.face d) = κ) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h <;> rw [h] <;> simp only [mem_filter, mem_univ, true_and]
    · exact ⟨ha0W, ha0κ⟩
    · exact ⟨ha1W, ha1κ⟩
    · exact ⟨ha2W, ha2κ⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [n01, n02]), card_pair n12] at this
  exact this

/-- the key face count -/
theorem full_faces_le (hT : T.IsTriangulation) (hW : W ≠ univ) (h3 : 3 ≤ W.card) :
    (univ.filter (fun f => isFull T W f)).card + 5 ≤ 2 * W.card := by
  have hF := full_le_comp T W hW
  set R := Fintype.card (regG T W).ConnectedComponent with hR
  by_cases hR2 : 2 ≤ R
  · obtain ⟨w0, hw0⟩ : W.Nonempty := card_pos.1 (by omega)
    have hZ := finrank_Zs_le T W hT.1
    have hS := finrank_Zs_ge T W w0 hw0
    have hW2 := card_Wdarts T W
    have hsum : (univ.filter (fun d => isW T W d)).card =
        ∑ κ : (regG T W).ConnectedComponent,
          (univ.filter (fun d => isW T W d ∧ (regG T W).connectedComponentMk (T.face d) = κ)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun d => (regG T W).connectedComponentMk (T.face d))
        (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun κ _ => ?_
      congr 1; ext d; simp
    have h3R : 3 * R ≤ (univ.filter (fun d => isW T W d)).card := by
      rw [hsum]
      calc 3 * R = ∑ _κ : (regG T W).ConnectedComponent, 3 := by simp [hR, mul_comm]
        _ ≤ _ := sum_le_sum fun κ _ => reg_three T W hT hR2 κ
    omega
  · omega

end Count
end CirclePack


-- ===== part S4 =====

/-! ## Circle packing, part S4: dart counts for the radii theorem -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section DartCount
variable {D : Type} [Fintype D] (T : DartMap D)

/-- all three vertices of the face of `d` lie in `W` -/
def allIn (W : Finset T.Vert) (d : D) : Prop :=
  T.src d ∈ W ∧ T.src (T.φ d) ∈ W ∧ T.src (T.φ (T.φ d)) ∈ W

lemma allIn_iff_full (hT : T.IsTriangulation) (W : Finset T.Vert) (d : D) :
    allIn T W d ↔ isFull T W (T.face d) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ x hx
    rcases face_darts T hT d x hx with rfl | rfl | rfl
    · exact ⟨h1, by rw [← src_phi]; exact h2⟩
    · exact ⟨h2, by rw [← src_phi]; exact h3⟩
    · refine ⟨h3, ?_⟩; rw [← src_phi, phi3 T hT]; exact h1
  · intro h
    have a := h d rfl
    have b := h (T.φ d) (face_phi T d)
    refine ⟨a.1, ?_, ?_⟩
    · rw [src_phi]; exact a.2
    · rw [src_phi]; exact b.2

lemma count_allIn (hT : T.IsTriangulation) (W : Finset T.Vert) :
    (univ.filter (fun d => allIn T W d)).card = 3 * (univ.filter (fun f => isFull T W f)).card := by
  rw [card_eq_sum_card_fiberwise (f := T.face) (t := univ) (fun _ _ => mem_univ _)]
  have : ∀ f : T.Face, ((univ.filter (fun d => allIn T W d)).filter (fun d => T.face d = f)).card =
      if isFull T W f then 3 else 0 := by
    intro f
    induction f using Quotient.ind with
    | _ e =>
      change ((univ.filter (fun d => allIn T W d)).filter (fun d => T.face d = T.face e)).card = _
      split_ifs with hf
      · rw [← card_face T hT e]; congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro hx; rw [allIn_iff_full T hT, hx]; exact hf
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
        intro hx'; rw [allIn_iff_full T hT, hx'] at hx; exact hf hx
  rw [sum_congr rfl fun f _ => this f, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
    mul_comm]

lemma full_zero_of_small (hT : T.IsTriangulation) (W : Finset T.Vert) (hW : W.card ≤ 2) :
    (univ.filter (fun f => isFull T W f)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro f _ hf
  induction f using Quotient.ind with
  | _ e =>
    have h := (allIn_iff_full T hT W e).2 hf
    obtain ⟨n1, n2, n3⟩ := verts_ne T hT e
    have hsub : ({T.src e, T.src (T.φ e), T.src (T.φ (T.φ e))} : Finset T.Vert) ⊆ W := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [n1, Ne.symm n3]), card_pair n2] at this
    omega

end DartCount
end CirclePack


-- ===== part L8 =====

/-! ## Circle packing, part L8: from a triangulation to a layout -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

section Glue
variable {D : Type} [Fintype D] {T : DartMap D}

/-- corner angle in a circle packing with radii `r` -/
noncomputable def angI (T : DartMap D) (r : T.Vert → ℝ) (d : D) : ℝ :=
  ang (r (T.src d)) (r (T.src (T.φ d))) (r (T.src (T.φ (T.φ d))))

lemma angI_pos (r : T.Vert → ℝ) (hr : ∀ v, 0 < r v) (d : D) : 0 < angI T r d :=
  ang_pos (hr _) (hr _) (hr _)

lemma angI_lt (r : T.Vert → ℝ) (hr : ∀ v, 0 < r v) (d : D) : angI T r d < Real.pi :=
  ang_lt_pi (hr _) (hr _) (hr _)

lemma angI_face (hT : T.IsTriangulation) (r : T.Vert → ℝ) (hr : ∀ v, 0 < r v) (d : D) :
    angI T r d + angI T r (T.φ d) + angI T r (T.φ (T.φ d)) = Real.pi := by
  unfold angI; simp only [phi3 T hT]; exact ang_sum (hr _) (hr _) (hr _)

lemma cross_rot (U x y : ℂ) (hU : ‖U‖ = 1) : cross (U * x) (U * y) = cross x y := by
  rw [cross_eq_im, cross_eq_im, map_mul]
  have h2 : starRingEnd ℂ U * U = 1 := by
    rw [Complex.conj_mul', hU]; simp
  rw [show starRingEnd ℂ U * starRingEnd ℂ x * (U * y) = (starRingEnd ℂ U * U) * (starRingEnd ℂ x * y) by ring,
    h2, one_mul]

lemma cross_real_exp (a b t : ℝ) :
    cross (a : ℂ) ((b : ℂ) * Complex.exp ((t : ℂ) * I)) = a * b * Real.sin t := by
  unfold cross
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, mul_zero, add_zero]
  ring

/-- the outer face dart sources are the three boundary vertices -/
noncomputable def bdry3 (T : DartMap D) (d0 : D) : Finset T.Vert :=
  {T.src d0, T.src (T.φ d0), T.src (T.φ (T.φ d0))}

lemma src_mem_bdry3 (hT : T.IsTriangulation) (d0 d : D) (hd : T.face d = T.face d0) :
    T.src d ∈ bdry3 T d0 := by
  unfold bdry3
  rcases face_darts T hT d0 d hd with rfl | rfl | rfl <;> simp

end Glue
end CirclePack


-- ===== part L9 =====

/-! ## Circle packing, part L9: the circle packing of a triangulation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

section Main
variable {D : Type} [Fintype D] {T : DartMap D}

/-- inner darts -/
abbrev InD (T : DartMap D) (o : T.Face) := {d : D // T.face d ≠ o}

noncomputable def Nphi (hT : T.IsTriangulation) (o : T.Face) : InD T o ≃ InD T o where
  toFun c := ⟨T.φ c.1, by rw [face_phi]; exact c.2⟩
  invFun c := ⟨T.φ (T.φ c.1), by rw [face_phi, face_phi]; exact c.2⟩
  left_inv c := Subtype.ext (by simp only; rw [phi3 T hT])
  right_inv c := Subtype.ext (by simp only; rw [phi3 T hT])

lemma Nphi_val (hT : T.IsTriangulation) (o : T.Face) (c : InD T o) : (Nphi hT o c).1 = T.φ c.1 := rfl

/-- the radii part: the hypotheses of `radii_exist` hold for a triangulation -/
theorem radii_tri (hT : T.IsTriangulation) (d0 : D) :
    ∃ x : T.Vert → ℝ, (∀ v ∈ bdry3 T d0, x v = 0) ∧
      ∀ v, v ∉ bdry3 T d0 → asum (Nphi hT (T.face d0)) (fun c => T.src c.1) x v = 2 * Real.pi := by
  set o := T.face d0 with ho
  set B := bdry3 T d0 with hB
  have hBne : B.Nonempty := ⟨T.src d0, by simp [hB, bdry3]⟩
  have hBc : B.card = 3 := by
    obtain ⟨n1, n2, n3⟩ := verts_ne T hT d0
    rw [hB, bdry3, card_insert_of_notMem (by simp [n1, Ne.symm n3]), card_pair n2]
  have hN3 : ∀ c, Nphi hT o (Nphi hT o (Nphi hT o c)) = c := by
    intro c; apply Subtype.ext; simp only [Nphi_val]; exact phi3 T hT c.1
  have hoB : ∀ d, T.face d = o → T.src d ∈ B := fun d hd => src_mem_bdry3 hT d0 d hd
  have hoB1 : ∀ d, T.face d = o → T.src (T.φ d) ∈ B := fun d hd =>
    src_mem_bdry3 hT d0 _ (by rw [face_phi]; exact hd)
  have hoB2 : ∀ d, T.face d = o → T.src (T.φ (T.φ d)) ∈ B := fun d hd =>
    src_mem_bdry3 hT d0 _ (by rw [face_phi, face_phi]; exact hd)
  have hcardD := card_eq T hT
  have hF := card_eq_three_F T hT
  have hV : (Fintype.card T.Vert) = T.V := by rw [DartMap.V, numCycles_eq_card]
  refine radii_exist (N := Nphi hT o) (vx := fun c => T.src c.1) hN3 B hBne ?_ ?_ ?_
  · -- upper sets
    intro U hU hUB
    show (univ.filter (fun c : InD T o => T.src c.1 ∈ U ∧ T.src (Nphi hT o c).1 ∈ U ∧
        T.src (Nphi hT o (Nphi hT o c)).1 ∈ U)).card + 3 ≤ 6 * U.card
    have hle : (univ.filter (fun c : InD T o => T.src c.1 ∈ U ∧ T.src (Nphi hT o c).1 ∈ U ∧
        T.src (Nphi hT o (Nphi hT o c)).1 ∈ U)).card ≤ (univ.filter (fun d => allIn T U d)).card := by
      apply card_le_card_of_injOn (fun c => c.1)
      · intro c hc; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
        exact hc
      · intro a _ b _ h; exact Subtype.ext h
    rw [count_allIn T hT] at hle
    by_cases hsmall : U.card ≤ 2
    · rw [full_zero_of_small T hT U hsmall] at hle
      have := card_pos.2 hU; omega
    · have hne : U ≠ univ := by
        intro h; obtain ⟨b, hb⟩ := hBne
        exact Finset.disjoint_left.1 hUB (by rw [h]; exact mem_univ b) hb
      have := full_faces_le T U hT hne (by omega)
      omega
  · -- lower sets
    intro L hL hLB
    show 6 * L.card + 3 ≤ (univ.filter (fun c : InD T o => T.src c.1 ∈ L ∨ T.src (Nphi hT o c).1 ∈ L ∨
        T.src (Nphi hT o (Nphi hT o c)).1 ∈ L)).card
    set W := univ \ L with hW
    have hWc : W.card = T.V - L.card := by
      rw [hW, card_sdiff, inter_univ, card_univ, hV]
    have hBW : B ⊆ W := by
      intro b hb; rw [hW, mem_sdiff]; exact ⟨mem_univ _, fun h => Finset.disjoint_left.1 hLB h hb⟩
    have hW3 : 3 ≤ W.card := by rw [← hBc]; exact card_le_card hBW
    have hWne : W ≠ univ := by
      intro h; obtain ⟨l, hl⟩ := hL
      have : l ∈ W := by rw [h]; exact mem_univ l
      rw [hW, mem_sdiff] at this; exact this.2 hl
    have hfull := full_faces_le T W hT hWne hW3
    have hcount := count_allIn T hT W
    -- darts meeting L
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset D)) (fun d => allIn T W d)
    rw [card_univ] at hsplit
    have hmeet : (univ.filter (fun d => ¬ allIn T W d)).card ≤
        (univ.filter (fun c : InD T o => T.src c.1 ∈ L ∨ T.src (Nphi hT o c).1 ∈ L ∨
          T.src (Nphi hT o (Nphi hT o c)).1 ∈ L)).card := by
      have hinj : ∀ d ∈ univ.filter (fun d => ¬ allIn T W d), T.face d ≠ o := by
        intro d hd hdo
        simp only [mem_filter, mem_univ, true_and] at hd
        apply hd
        refine ⟨hBW (hoB d hdo), hBW (hoB1 d hdo), hBW (hoB2 d hdo)⟩
      have c0 : InD T o := ⟨T.α d0, by rw [ho]; exact face_alpha_ne T hT d0⟩
      apply card_le_card_of_injOn (fun d => if h : T.face d ≠ o then (⟨d, h⟩ : InD T o) else c0)
      · intro d hd
        have hdo := hinj d hd
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, dif_pos hdo] at hd ⊢
        simp only [allIn, hW, mem_sdiff, mem_univ, true_and, not_and_or, not_not] at hd
        simpa [Nphi_val] using hd
      · intro a ha b hb h
        have hao := hinj a ha; have hbo := hinj b hb
        simp only [dif_pos hao, dif_pos hbo] at h
        exact congrArg Subtype.val h
    have hVL : L.card ≤ T.V := by rw [← hV]; exact card_le_univ L
    omega
  · -- connectivity
    intro g hg0 hgc v
    have hstep : ∀ d : D, g (T.src d) = g (T.dst d) := by
      intro d
      by_cases hd : T.face d = o
      · have hα : T.face (T.α d) ≠ o := by rw [← hd]; exact face_alpha_ne T hT d
        have := hgc ⟨T.α d, hα⟩
        simp only [Nphi_val] at this
        rw [src_phi] at this
        rw [show T.src (T.α d) = T.dst d from rfl] at this
        rw [this, dst_def, T.α_sq]
      · have := hgc ⟨d, hd⟩
        simp only [Nphi_val] at this
        rw [this, src_phi]
    have hconn := hT.1.1.2
    obtain ⟨W⟩ := hconn.preconnected v (T.src d0)
    have : ∀ (a b : T.Vert) (p : T.graph.Walk a b), g a = g b := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨-, d, hd1, hd2⟩ := h
        rw [← hd1, hstep d, hd2]; exact ih
    rw [this _ _ W]
    exact hg0 _ (by simp [hB, bdry3])

end Main
end CirclePack


-- ===== part L10 =====

/-! ## Circle packing, part L10: the layout of a triangulation and its packing -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset Complex
open scoped Classical

section Main2
variable {D : Type} [Fintype D] {T : DartMap D}

/-- inner angle sum -/
noncomputable def sigIn (T : DartMap D) (o : T.Face) (r : T.Vert → ℝ) (v : T.Vert) : ℝ :=
  ∑ d ∈ univ.filter (fun d => T.src d = v ∧ T.face d ≠ o), angI T r d

lemma asum_eq_sigIn (hT : T.IsTriangulation) (o : T.Face) (x : T.Vert → ℝ) (v : T.Vert) :
    asum (Nphi hT o) (fun c => T.src c.1) x v = sigIn T o (fun w => Real.exp (x w)) v := by
  unfold asum sigIn
  have hmap : (univ.filter (fun c : InD T o => T.src c.1 = v)).map (Function.Embedding.subtype _) =
      univ.filter (fun d => T.src d = v ∧ T.face d ≠ o) := by
    ext d
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨hc, c.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨d, h2⟩, h1, rfl⟩
  rw [← hmap, Finset.sum_map]
  rfl

theorem packing_tri (hT : T.IsTriangulation) (d0 : D) :
    ∃ (c : T.Vert → ℂ) (r : T.Vert → ℝ), (∀ v, 0 < r v) ∧
      (∀ u v, inn (T.face d0) u → inn (T.face d0) v → u ≠ v → r u + r v ≤ ‖c u - c v‖) ∧
      (∀ u v, inn (T.face d0) u → inn (T.face d0) v → u ≠ v →
        (‖c u - c v‖ = r u + r v ↔ T.graph.Adj u v)) := by
  set o := T.face d0 with ho
  set B := bdry3 T d0 with hB
  obtain ⟨x, hx0, hxs⟩ := radii_tri hT d0
  set r : T.Vert → ℝ := fun w => Real.exp (x w) with hr
  have hrpos : ∀ v, 0 < r v := fun v => Real.exp_pos _
  have hsig : ∀ v, v ∉ B → sigIn T o r v = 2 * Real.pi := by
    intro v hv; rw [← asum_eq_sigIn hT o x v]; exact hxs v hv
  -- basic facts about the outer face
  have hoB : ∀ d, T.face d = o → T.src d ∈ B := fun d hd => src_mem_bdry3 hT d0 d hd
  obtain ⟨n1, n2, n3⟩ := verts_ne T hT d0
  -- at most one outer dart at each vertex
  have huniq : ∀ d e, T.face d = o → T.face e = o → T.src d = T.src e → d = e := by
    intro d e hd he hde
    rcases face_darts T hT d e (he.trans hd.symm) with h | h | h
    · exact h.symm
    · exfalso; obtain ⟨m1, -, -⟩ := verts_ne T hT d; exact m1 (hde.trans (by rw [h]))
    · exfalso; obtain ⟨-, -, m3⟩ := verts_ne T hT d; exact m3 (by rw [← h]; exact hde.symm)
  -- the inner vertices' angle sums and the Euler count of the boundary
  have hsumAll : ∑ v, sigIn T o r v = Real.pi / 3 * (Fintype.card D - 3) := by
    have h1 : ∑ v, sigIn T o r v = ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r d := by
      unfold sigIn
      rw [← Finset.sum_fiberwise (univ.filter (fun d => T.face d ≠ o)) T.src]
      refine sum_congr rfl fun v _ => ?_
      congr 1; ext d; simp [and_comm]
    rw [h1]
    -- corners of inner faces, three per face
    have h3 : 3 * ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r d =
        ∑ d ∈ univ.filter (fun d => T.face d ≠ o), Real.pi := by
      have e1 : ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r (T.φ d) =
          ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r d := by
        apply Finset.sum_nbij' (fun d => T.φ d) (fun d => T.φ (T.φ d))
        · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rwa [face_phi]
        · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rwa [face_phi, face_phi]
        · intro d _; exact phi3 T hT d
        · intro d _; exact phi3 T hT d
        · intro d _; rfl
      have e2 : ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r (T.φ (T.φ d)) =
          ∑ d ∈ univ.filter (fun d => T.face d ≠ o), angI T r d := by
        apply Finset.sum_nbij' (fun d => T.φ (T.φ d)) (fun d => T.φ d)
        · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rwa [face_phi, face_phi]
        · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢; rwa [face_phi]
        · intro d _; exact phi3 T hT d
        · intro d _; rw [phi3 T hT]
        · intro d _; rfl
      rw [← sum_congr rfl fun d _ => angI_face hT r hrpos d, sum_add_distrib, sum_add_distrib, e1, e2]
      ring
    rw [sum_const, nsmul_eq_mul] at h3
    have hc : ((univ.filter (fun d => T.face d ≠ o)).card : ℝ) = Fintype.card D - 3 := by
      have := card_filter_add_card_filter_not (s := (univ : Finset D)) (fun d => T.face d = o)
      rw [card_univ] at this
      have h3o : (univ.filter (fun d => T.face d = o)).card = 3 := card_face T hT d0
      have : (univ.filter (fun d => ¬ T.face d = o)).card = Fintype.card D - 3 := by omega
      rw [this]
      have : 3 ≤ Fintype.card D := by omega
      push_cast [this]; ring
    rw [hc] at h3
    linarith
  have hBsum : ∑ v ∈ B, sigIn T o r v = Real.pi := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset T.Vert)) (fun v => v ∈ B)
      (sigIn T o r)
    have hfB : univ.filter (fun v => v ∈ B) = B := by ext v; simp
    rw [hfB] at hsplit
    have hrest : ∑ v ∈ univ.filter (fun v => v ∉ B), sigIn T o r v =
        2 * Real.pi * (Fintype.card T.Vert - 3) := by
      rw [sum_congr rfl fun v hv => hsig v (mem_filter.1 hv).2, sum_const, nsmul_eq_mul]
      have hBc : B.card = 3 := by
        rw [hB, bdry3, card_insert_of_notMem (by simp [n1, Ne.symm n3]), card_pair n2]
      have := card_filter_add_card_filter_not (s := (univ : Finset T.Vert)) (fun v => v ∈ B)
      rw [hfB, hBc, card_univ] at this
      have h3 : 3 ≤ Fintype.card T.Vert := by omega
      have : (univ.filter (fun v => v ∉ B)).card = Fintype.card T.Vert - 3 := by omega
      rw [this]; push_cast [h3]; ring
    have hcardD := card_eq T hT
    have hV : (Fintype.card T.Vert) = T.V := by rw [DartMap.V, numCycles_eq_card]
    rw [hsumAll, hrest] at hsplit
    have hD : (Fintype.card D : ℝ) = 6 * Fintype.card T.Vert - 12 := by
      rw [hV]; have : (Fintype.card D : ℝ) + 12 = 6 * T.V := by exact_mod_cast hcardD
      linarith
    rw [hD] at hsplit
    linarith
  -- the outer face sum over B
  have hBface : ∀ e, T.face e = o → ∀ f : T.Vert → ℝ,
      f (T.src e) + f (T.src (T.φ e)) + f (T.src (T.φ (T.φ e))) = ∑ v ∈ B, f v := by
    intro e he f
    have hB' : B = {T.src d0, T.src (T.φ d0), T.src (T.φ (T.φ d0))} := rfl
    rw [hB', sum_insert (by simp [n1, Ne.symm n3]), sum_pair n2]
    rcases face_darts T hT d0 e he with rfl | rfl | rfl
    · ring
    · simp only [phi3 T hT]; ring
    · simp only [phi3 T hT]; ring
  -- angle sums at boundary vertices are in (0, π)
  have hsigpos : ∀ e, T.face e = o → 0 < sigIn T o r (T.src e) := by
    intro e he
    have hin : T.face (T.σ e) ≠ o := by
      rw [← phi_alpha, face_phi, ← he]; exact face_alpha_ne T hT e
    have hmem : T.σ e ∈ univ.filter (fun d => T.src d = T.src e ∧ T.face d ≠ o) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨src_sigma T e, hin⟩
    exact lt_of_lt_of_le (angI_pos r hrpos _) (single_le_sum (fun d _ => (angI_pos r hrpos d).le) hmem)
  have hsiglt : ∀ e, T.face e = o → sigIn T o r (T.src e) < Real.pi := by
    intro e he
    have hs := hBface e he (sigIn T o r)
    rw [hBsum] at hs
    have h1 := hsigpos (T.φ e) (by rw [face_phi]; exact he)
    have h2 := hsigpos (T.φ (T.φ e)) (by rw [face_phi, face_phi]; exact he)
    linarith
  -- corner angles
  set θ : D → ℝ := fun d => if T.face d = o then 2 * Real.pi - sigIn T o r (T.src d) else angI T r d
    with hθdef
  have hθin : ∀ d, T.face d ≠ o → θ d = ang (r (T.src d)) (r (T.src (T.φ d))) (r (T.src (T.φ (T.φ d)))) := by
    intro d hd; simp only [hθdef, if_neg hd]; rfl
  have hin : ∀ d, T.face d ≠ o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = Real.pi := by
    intro d hd
    have h1 : T.face (T.φ d) ≠ o := by rwa [face_phi]
    have h2 : T.face (T.φ (T.φ d)) ≠ o := by rwa [face_phi, face_phi]
    simp only [hθdef, if_neg hd, if_neg h1, if_neg h2]
    exact angI_face hT r hrpos d
  have hout : ∀ d, T.face d = o → θ d + θ (T.φ d) + θ (T.φ (T.φ d)) = 5 * Real.pi := by
    intro d hd
    have h1 : T.face (T.φ d) = o := by rwa [face_phi]
    have h2 : T.face (T.φ (T.φ d)) = o := by rwa [face_phi, face_phi]
    simp only [hθdef, if_pos hd, if_pos h1, if_pos h2]
    have := hBface d hd (sigIn T o r)
    rw [hBsum] at this
    linarith
  have hvert : ∀ v, ∑ d ∈ univ.filter (fun d => T.src d = v), θ d = 2 * Real.pi := by
    intro v
    have hsplit := sum_filter_add_sum_filter_not (s := univ.filter (fun d => T.src d = v))
      (fun d => T.face d = o) θ
    have hinner : ∑ d ∈ (univ.filter (fun d => T.src d = v)).filter (fun d => ¬ T.face d = o), θ d =
        sigIn T o r v := by
      unfold sigIn; rw [filter_filter]
      refine sum_congr rfl fun d hd => ?_
      simp only [mem_filter, mem_univ, true_and] at hd
      simp only [hθdef, if_neg hd.2]
    rw [hinner] at hsplit
    by_cases hvB : v ∈ B
    · obtain ⟨e, heo, hev⟩ : ∃ e, T.face e = o ∧ T.src e = v := by
        simp only [hB, bdry3, mem_insert, mem_singleton] at hvB
        rcases hvB with h | h | h
        · exact ⟨d0, rfl, h.symm⟩
        · exact ⟨T.φ d0, face_phi T d0, h.symm⟩
        · exact ⟨T.φ (T.φ d0), by rw [face_phi, face_phi], h.symm⟩
      have hone : (univ.filter (fun d => T.src d = v)).filter (fun d => T.face d = o) = {e} := by
        ext d; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact huniq d e h2 heo (h1.trans hev.symm)
        · rintro rfl; exact ⟨hev, heo⟩
      rw [hone, sum_singleton] at hsplit
      simp only [hθdef, if_pos heo, hev] at hsplit
      linarith
    · have hnone : (univ.filter (fun d => T.src d = v)).filter (fun d => T.face d = o) = ∅ := by
        rw [filter_eq_empty_iff]
        intro d hd hdo; simp only [mem_filter, mem_univ, true_and] at hd
        exact hvB (hd ▸ hoB d hdo)
      rw [hnone, sum_empty, zero_add, hsig v hvB] at hsplit
      exact hsplit.symm
  obtain ⟨ψ, h1, h2⟩ := dirs_exist hT hin hout hvert
  obtain ⟨p, hp⟩ := positions_exist hT hrpos hθin h1 h2
  -- orientation of the faces
  have hQ : ∀ d, Qd p d - Pd p d = U ψ d * ((r (T.src d) + r (T.src (T.φ d)) : ℝ) : ℂ) := by
    intro d; unfold Qd Pd; rw [src_phi, hp d]; unfold zz; ring
  have hRo : ∀ d, Rd p d - Pd p d = zz T r ψ d + zz T r ψ (T.φ d) := by
    intro d; unfold Rd Pd
    rw [← hp d, ← hp (T.φ d), src_phi T d, ← src_phi T (T.φ d)]; ring
  have hccw : ∀ d, T.face d ≠ o → 0 < cross (Qd p d - Pd p d) (Rd p d - Pd p d) := by
    intro d hd
    have hUφφ : U ψ (T.φ (T.φ d)) = -(U ψ d * Complex.exp (((θ d : ℝ) : ℂ) * I)) := by
      rw [U_phi h2 (T.φ d), U_phi h2 d]
      have hs := hin d hd
      have hexp : Complex.exp (((-θ (T.φ d) : ℝ) : ℂ) * I) * Complex.exp (((-θ (T.φ (T.φ d)) : ℝ) : ℂ) * I) =
          - Complex.exp (((θ d : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]
        have e : (((-θ (T.φ d) : ℝ) : ℂ) * I) + (((-θ (T.φ (T.φ d)) : ℝ) : ℂ) * I) =
            ((θ d : ℝ) : ℂ) * I - Real.pi * I := by
          rw [show θ (T.φ (T.φ d)) = Real.pi - θ d - θ (T.φ d) by linarith]; push_cast; ring
        rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
      linear_combination (U ψ d) * hexp
    have hR : Rd p d - Pd p d = U ψ d * (((r (T.src (T.φ (T.φ d))) + r (T.src d) : ℝ) : ℂ) *
        Complex.exp (((θ d : ℝ) : ℂ) * I)) := by
      have hpp := hp (T.φ (T.φ d))
      unfold Rd Pd
      have e1 : T.dst (T.φ (T.φ d)) = T.src d := by rw [← src_phi, phi3 T hT]
      rw [e1] at hpp
      have hneg : p (T.src (T.φ (T.φ d))) - p (T.src d) = - zz T r ψ (T.φ (T.φ d)) := by
        rw [← hpp]; ring
      rw [hneg]; unfold zz; rw [e1, hUφφ]; push_cast; ring
    rw [hQ, hR, cross_rot _ _ _ (U_norm d), cross_real_exp]
    have := hrpos (T.src d); have := hrpos (T.src (T.φ d)); have := hrpos (T.src (T.φ (T.φ d)))
    have hθd : 0 < θ d ∧ θ d < Real.pi := by
      rw [hθin d hd]; exact ⟨ang_pos (hrpos _) (hrpos _) (hrpos _), ang_lt_pi (hrpos _) (hrpos _) (hrpos _)⟩
    have := Real.sin_pos_of_pos_of_lt_pi hθd.1 hθd.2
    positivity
  have hcw : ∀ d, T.face d = o → cross (Qd p d - Pd p d) (Rd p d - Pd p d) < 0 := by
    intro d hd
    have h1' : T.face (T.φ d) = o := by rwa [face_phi]
    have hzd : zz T r ψ d = Qd p d - Pd p d := by unfold Qd Pd; rw [src_phi, hp d]
    rw [hRo, hzd]
    have hzφ : zz T r ψ (T.φ d) = U ψ d * (((-(r (T.src (T.φ d)) + r (T.src (T.φ (T.φ d)))) : ℝ) : ℂ) *
        Complex.exp (((-θ (T.φ d) : ℝ) : ℂ) * I)) := by
      unfold zz; rw [U_phi h2 d, ← src_phi T (T.φ d)]; push_cast; ring
    have hlin : cross (Qd p d - Pd p d) (Qd p d - Pd p d + zz T r ψ (T.φ d)) =
        cross (Qd p d - Pd p d) (zz T r ψ (T.φ d)) := by
      unfold cross; simp only [add_re, add_im]; ring
    rw [hlin, hQ, hzφ, cross_rot _ _ _ (U_norm d), cross_real_exp, Real.sin_neg]
    have hθφ : θ (T.φ d) = 2 * Real.pi - sigIn T o r (T.src (T.φ d)) := by
      simp only [hθdef, if_pos h1']
    have hs1 := hsigpos (T.φ d) h1'
    have hs2 := hsiglt (T.φ d) h1'
    have hsin : Real.sin (θ (T.φ d)) < 0 := by
      rw [hθφ, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
      have := Real.sin_pos_of_pos_of_lt_pi hs1 hs2
      linarith
    have hpos := mul_pos (add_pos (hrpos (T.src d)) (hrpos (T.src (T.φ d))))
      (add_pos (hrpos (T.src (T.φ d))) (hrpos (T.src (T.φ (T.φ d)))))
    nlinarith
  have hθ : ∀ d, (∀ x, T.src x = T.src d → T.face x ≠ o) → 0 < θ d ∧ θ d < Real.pi := by
    intro d hdi
    rw [hθin d (hdi d rfl)]
    exact ⟨ang_pos (hrpos _) (hrpos _) (hrpos _), ang_lt_pi (hrpos _) (hrpos _) (hrpos _)⟩
  let L : Layout T o := ⟨r, p, ψ, θ, hrpos, hp, h1, h2, hccw, hcw, hθ, fun d _ => hvert (T.src d)⟩
  refine ⟨p, r, hrpos, fun u v hu hv huv => disks_disjoint L hT u v hu hv huv,
    fun u v hu hv huv => ⟨fun h => ?_, fun h => adj_dist L u v h⟩⟩
  by_contra hna
  exact disks_nontangent L hT u v hu hv huv hna h

end Main2
end CirclePack


-- ===== part X1 =====

/-! ## Circle packing, part X1: stellar subdivision of a face of a triangulation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Stellar
variable {D : Type} [Fintype D] (T : DartMap D)

/-- weight of long faces -/
def wlong (L : ℕ) : ℕ := if L ≤ 3 then 0 else 1

lemma addLeaf_src_some_none (d : D) :
    (T.addLeaf d).src (some none) = (T.addLeaf d).src (some (some d)) := by
  rw [← (T.addLeaf d).src_σ (some none)]; rfl

lemma addLeaf_phi_last (hT : T.IsTriangulation) (d : D) :
    (T.addLeaf d).φ (some (some (T.φ (T.φ d)))) = some none := by
  rw [addLeaf_φ]
  show (insertBefore (insertBefore T.φ d) (some d)) (some (some (T.φ (T.φ d)))) = some none
  simp [insertBefore, phi3 T hT]

lemma addLeaf_adj_iff (hg : T.IsGenusZero) (hs : T.IsSimple) (d : D) (ιV : T.Vert ↪ (T.addLeaf d).Vert)
    (hsrc : ∀ x : D, ιV (T.src x) = (T.addLeaf d).src (some (some x)))
    (hne : ∀ u : T.Vert, ιV u ≠ (T.addLeaf d).src none)
    (hadj : ∀ u v : T.Vert, T.graph.Adj u v → (T.addLeaf d).graph.Adj (ιV u) (ιV v)) (a b : T.Vert) :
    (T.addLeaf d).graph.Adj (ιV a) (ιV b) ↔ T.graph.Adj a b := by
  refine ⟨fun h => ?_, hadj a b⟩
  obtain ⟨hab, x, hx1, hx2⟩ := h
  have hab' : a ≠ b := fun h' => hab (by rw [h'])
  rcases x with _ | _ | y
  · exact absurd hx1.symm (hne a)
  · -- dst (some none) = src none
    have : (T.addLeaf d).dst (some none) = (T.addLeaf d).src none := rfl
    rw [this] at hx2; exact absurd hx2.symm (hne b)
  · have h1 : (T.addLeaf d).src (some (some y)) = ιV (T.src y) := (hsrc y).symm
    have h2 : (T.addLeaf d).dst (some (some y)) = ιV (T.dst y) := by
      rw [show (T.addLeaf d).dst (some (some y)) = (T.addLeaf d).src (some (some (T.α y))) from rfl,
        ← hsrc]; rfl
    rw [h1] at hx1; rw [h2] at hx2
    exact ⟨hab', y, ιV.injective hx1, ιV.injective hx2⟩

/-- a genus-0 simple map with `|D| = 3F` is a triangulation's face structure -/
lemma faces_le_three_of_card {D' : Type} [Fintype D'] (M : DartMap D') (hg : M.IsGenusZero)
    (hs : M.IsSimple) (hV : 3 ≤ M.V) (hc : Fintype.card D' = 3 * M.F) : ∀ f, M.faceLen f ≤ 3 := by
  intro f
  have hge : ∀ g, 3 ≤ M.faceLen g := fun g => M.faceLen_ge_three hg.1 hs hV g
  have hsum : ∑ g : M.Face, M.faceLen g = Fintype.card D' := by
    unfold faceLen
    rw [← card_univ, card_eq_sum_card_fiberwise (f := M.face) (t := univ) (fun _ _ => mem_univ _)]
  have hF : (univ : Finset M.Face).card = M.F := by rw [card_univ, DartMap.F, numCycles_eq_card]
  by_contra hlt; push Not at hlt
  have : ∑ g : M.Face, 3 < ∑ g : M.Face, M.faceLen g :=
    sum_lt_sum (fun g _ => hge g) ⟨f, mem_univ _, hlt⟩
  rw [sum_const, hF, smul_eq_mul, hsum] at this; omega

/-- stellar subdivision: a new vertex in the face of `d`, joined to its three corners -/
theorem stellar (hT : T.IsTriangulation) (hV : 3 ≤ T.V) (d : D) :
    ∃ (D' : Type) (_ : Fintype D') (T' : DartMap D') (ι : T.Vert ↪ T'.Vert) (s : T'.Vert) (d' : D'),
      T'.IsTriangulation ∧ (∀ v, ι v ≠ s) ∧ (∀ a b, T'.graph.Adj (ι a) (ι b) ↔ T.graph.Adj a b) ∧
      T'.src d' = s ∧ T'.src (T'.φ d') = ι (T.src (T.φ (T.φ d))) ∧
      T'.src (T'.φ (T'.φ d')) = ι (T.src d) := by
  have hlen3 : ∀ f : T.Face, T.faceLen f = 3 := tri_faceLen_eq_three T hT hV
  -- step 1: a leaf at `src d`
  set M1 := T.addLeaf d with hM1
  obtain ⟨hg1, hs1, ιV1, ιF1, h1src, h1ne, h1adj, h1leaf, h1face, h1none, h1φ, h1len, h1leneq⟩ :=
    T.addLeaf_properties d hT.1 hT.2.1
  have hpow1 : ∀ j, j < 3 → (M1.φ ^ (j + 1)) none = some (some ((T.φ ^ j) d)) := by
    intro j hj; exact T.addLeaf_φ_pow d j (by rw [hlen3]; exact hj)
  have hlenM1 : M1.faceLen (M1.face none) = 5 := by rw [h1none, h1leneq, hlen3]
  -- step 2: chord from the leaf to `src (φ d)`
  set d₂ : Option (Option D) := some (some (T.φ d)) with hd₂
  have hd₂pow : (M1.φ ^ 2) none = d₂ := by simpa using hpow1 1 (by norm_num)
  have hface12 : M1.face none = M1.face d₂ := by
    rw [← hd₂pow]; exact (toOrbit_pow M1.φ 2 none).symm
  have hsrc12 : M1.src none ≠ M1.src d₂ := by rw [hd₂, ← h1src]; exact (h1ne _).symm
  have hnadj12 : ¬ M1.graph.Adj (M1.src none) (M1.src d₂) := by
    rw [hd₂, ← h1src, h1leaf]; exact (verts_ne T hT d).1.symm
  set M2 := M1.addChord none d₂ with hM2
  obtain ⟨hg2, hs2, ιV2, h2src, h2d1, h2d2, h2adj, -, h2len1, h2len2, h2pow, h2w⟩ :=
    M1.addChord_properties none d₂ hg1 hs1 hface12 (by simp [hd₂]) hsrc12 hnadj12 (k₁ := 2)
      (by norm_num) (by rw [hlenM1]; norm_num) hd₂pow
  rw [hlenM1] at h2len2 h2pow h2w
  -- step 3: chord from the leaf to `src (φ² d)`
  set d₃ : Option (Option (Option (Option D))) := some (some (some (some (T.φ (T.φ d))))) with hd₃
  have hd₃pow : (M2.φ ^ 2) (some none) = d₃ := by
    have := h2pow 1 (by norm_num)
    rw [show 2 + 1 = 3 by rfl, hpow1 2 (by norm_num)] at this
    simpa [hd₃, pow_two, Equiv.Perm.mul_apply] using this
  have hface23 : M2.face (some none) = M2.face d₃ := by
    rw [← hd₃pow]; exact (toOrbit_pow M2.φ 2 (some none)).symm
  have hsrc_d₃ : M2.src d₃ = ιV2 (ιV1 (T.src (T.φ (T.φ d)))) := by
    rw [hd₃, ← h2src, ← h1src]
  have hsrc_sn : M2.src (some none) = ιV2 (M1.src none) := h2d1.symm
  have hsrc23 : M2.src (some none) ≠ M2.src d₃ := by
    rw [hsrc_sn, hsrc_d₃]; intro h; exact h1ne _ (ιV2.injective h).symm
  have hnadj23 : ¬ M2.graph.Adj (M2.src (some none)) (M2.src d₃) := by
    rw [hsrc_sn, hsrc_d₃, h2adj, h1leaf]
    push Not
    refine ⟨(verts_ne T hT d).2.2, ?_, ?_⟩
    · intro _ h; rw [hd₂, ← h1src] at h
      exact (verts_ne T hT d).2.1.symm (ιV1.injective h)
    · intro h; exact absurd h (by rw [hd₂, ← h1src]; exact (h1ne _).symm)
  set M3 := M2.addChord (some none) d₃ with hM3
  obtain ⟨hg3, hs3, ιV3, h3src, h3d1, h3d2, h3adj, -, h3len1, h3len2, h3pow, h3w⟩ :=
    M2.addChord_properties (some none) d₃ hg2 hs2 hface23 (by simp [hd₃]) hsrc23 hnadj23 (k₁ := 2)
      (by norm_num) (by rw [h2len2]; norm_num) hd₃pow
  rw [h2len2] at h3len2 h3pow h3w
  -- all faces of M3 are triangles (counting darts)
  have hV3 : 3 ≤ M3.V := by
    rw [M2.addChord_V, M1.addChord_V, T.addLeaf_V]; omega
  have hle3 : ∀ f : M3.Face, M3.faceLen f ≤ 3 := by
    apply faces_le_three_of_card M3 hg3 hs3 hV3
    have h1 := card_eq_three_F T hT
    have h2 := T.two_mul_E
    have h3 := hT.1.2
    have h4 : 2 * M3.E = _ := M3.two_mul_E
    have h5 : M3.V + M3.F = M3.E + 2 := hg3.2
    have h6 : M3.V = T.V + 1 := by rw [M2.addChord_V, M1.addChord_V, T.addLeaf_V]
    have h7 : Fintype.card (Option (Option (Option (Option (Option (Option D)))))) =
        Fintype.card D + 6 := by simp [Fintype.card_option]
    omega
  have hT3 : M3.IsTriangulation := isTriangulation_of_faceLen_le_three M3 hg3 hs3 hV3 hle3
  -- vertices
  set ι : T.Vert ↪ M3.Vert := ιV1.trans (ιV2.trans ιV3).toEmbedding with hι
  have hιapp : ∀ v, ι v = ιV3 (ιV2 (ιV1 v)) := fun v => rfl
  refine ⟨_, inferInstance, M3, ι, ιV3 (ιV2 (M1.src none)), some none, hT3, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h; rw [hιapp] at h; exact h1ne v (ιV2.injective (ιV3.injective h))
  · intro a b
    rw [hιapp, hιapp, h3adj, h2adj]
    have hna : ∀ v, ιV2 (ιV1 v) ≠ M2.src (some none) := by
      intro v h; rw [hsrc_sn] at h; exact h1ne v (ιV2.injective h)
    have hnb : ∀ v, ιV1 v ≠ M1.src none := h1ne
    simp only [hna, hnb, false_and, and_false, or_false]
    exact addLeaf_adj_iff T hT.1 hT.2.1 d ιV1 h1src h1ne h1adj a b
  · rw [← h3d1, hsrc_sn]
  · have := h3pow 0 (by norm_num)
    simp only [zero_add, pow_one, add_zero] at this
    rw [this, hd₃pow, ← h3src, hsrc_d₃]
    exact (hιapp _).symm
  · have := h3pow 1 (by norm_num)
    have e : M3.φ (M3.φ (some none)) = (M3.φ ^ (1 + 1)) (some none) := by
      simp [pow_succ, Equiv.Perm.mul_apply]
    rw [e, this, ← h3src]
    have h2 := h2pow 2 (by norm_num)
    rw [show 2 + 2 = 4 by rfl] at h2
    rw [show (2 : ℕ) + 1 = 2 + 1 from rfl, h2, ← h2src]
    have h4 : (M1.φ ^ 4) none = some none := by
      rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, Equiv.Perm.mul_apply, hpow1 2 (by norm_num)]
      simpa [pow_two, Equiv.Perm.mul_apply] using addLeaf_phi_last T hT d
    rw [h4, addLeaf_src_some_none, ← h1src]
    exact (hιapp _).symm

end Stellar
end CirclePack


-- ===== part X2 =====

/-! ## Circle packing, part X2: deleting an edge of a triangulation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Delete
variable {D : Type} [Fintype D] (T : DartMap D)

abbrev DD (d : D) := {x : D // x ≠ d ∧ x ≠ T.α d}

lemma sigma_ne_self (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d : D) : T.σ d ≠ d := by
  intro h
  have h3 := tri_vertDeg_ge_three T hT hV4 (T.src d)
  have := (vertDeg_eq_min_period T d).2 1 one_pos (by omega)
  exact this (by simpa using h)

/-- the third vertices of the two faces at an edge differ -/
lemma third_ne (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d : D) :
    T.src (T.φ (T.φ d)) ≠ T.src (T.φ (T.φ (T.α d))) := by
  intro h
  -- then φ d and α(φ² α d) are parallel darts out of dst d
  have e1 : T.src (T.φ d) = T.src (T.α (T.φ (T.φ (T.α d)))) := by
    have h1 : T.src (T.α (T.φ (T.φ (T.α d)))) = T.src (T.φ (T.φ (T.φ (T.α d)))) :=
      (src_phi T _).symm
    rw [h1, phi3 T hT, src_phi] <;> rfl
  have e2 : T.dst (T.φ d) = T.dst (T.α (T.φ (T.φ (T.α d)))) := by
    rw [← src_phi, dst_def, T.α_sq, h]
  have hpar := hT.2.1.2 _ _ e1 e2
  -- around v = dst d: σ (α d) = φ d and σ (φ d) = α d, so vertDeg v = 2
  have s1 : T.σ (T.α d) = T.φ d := by rw [← phi_alpha, T.α_sq]
  have s2 : T.σ (T.φ d) = T.α d := by
    rw [hpar, ← phi_alpha, T.α_sq, phi3 T hT]
  have h3 := tri_vertDeg_ge_three T hT hV4 (T.src (T.α d))
  have := (vertDeg_eq_min_period T (T.α d)).2 2 (by norm_num) (by omega)
  apply this
  simp [pow_two, Equiv.Perm.mul_apply, s1, s2]

/-- deleting an edge of a triangulation keeps genus 0 -/
theorem deleteEdge_tri (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d : D) :
    (T.deleteEdge d).IsGenusZero ∧ (T.deleteEdge d).IsSimple ∧
    ∃ (ι : (T.deleteEdge d).Vert ≃ T.Vert),
      (∀ x : DD T d, ι ((T.deleteEdge d).src x) = T.src x.1) ∧
      (∀ u v : (T.deleteEdge d).Vert, (T.deleteEdge d).graph.Adj u v ↔
        (T.graph.Adj (ι u) (ι v) ∧ ¬ ((ι u = T.src d ∧ ι v = T.dst d) ∨ (ι u = T.dst d ∧ ι v = T.src d)))) := by
  set M := T with hMdef
  have hg0 := hT.1
  have hsimp := hT.2.1
  have hσd := sigma_ne_self T hT hV4 d
  have hσαd := sigma_ne_self T hT hV4 (T.α d)
  -- every vertex keeps a dart
  have hsurv : ∀ u : M.Vert, ∃ x : DD M d, M.src x.1 = u := by
    intro u
    induction u using Quotient.ind with
    | _ y =>
      by_cases hy : y ≠ d ∧ y ≠ M.α d
      · exact ⟨⟨y, hy⟩, rfl⟩
      · have hσ1 : M.σ y ≠ d ∧ M.σ y ≠ M.α d := by
          rcases (by tauto : y = d ∨ y = M.α d) with hy' | hy'
          · rw [hy']; refine ⟨hσd, fun h => ?_⟩
            have := congrArg M.src h; rw [src_sigma] at this; exact hsimp.1 d this
          · rw [hy']; refine ⟨fun h => ?_, hσαd⟩
            have := congrArg M.src h; rw [src_sigma] at this; exact hsimp.1 d this.symm
        exact ⟨⟨M.σ y, hσ1⟩, src_sigma M y⟩
  let f : (M.deleteEdge d).Vert → M.Vert := fun u =>
    Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
      (toOrbit_eq_iff M.σ a.1 b.1).mpr ((M.deleteEdge_sameCycle_σ d a b).mp hab))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr
            ((M.deleteEdge_sameCycle_σ d a b).mpr ((toOrbit_eq_iff M.σ a.1 b.1).mp h))
    · intro u
      obtain ⟨x, hx⟩ := hsurv u
      exact ⟨(M.deleteEdge d).src x, hx⟩
  let ι : (M.deleteEdge d).Vert ≃ M.Vert := Equiv.ofBijective f hf_bij
  have hι_src : ∀ x : DD M d, ι ((M.deleteEdge d).src x) = M.src x.1 := fun _ => rfl
  have hι_dst : ∀ x : DD M d, ι ((M.deleteEdge d).dst x) = M.dst x.1 := fun _ => rfl
  -- the path u - w - v around the deleted edge
  set w := M.src (M.φ (M.φ d)) with hw
  have hdw : M.φ d ≠ d ∧ M.φ d ≠ M.α d := by
    refine ⟨phi_ne M hT d, fun h => ?_⟩
    have := congrArg M.face h; rw [face_phi] at this; exact face_alpha_ne M hT d this.symm
  have hdw2 : M.φ (M.φ d) ≠ d ∧ M.φ (M.φ d) ≠ M.α d := by
    refine ⟨phi_phi_ne M hT d, fun h => ?_⟩
    have := congrArg M.face h; rw [face_phi, face_phi] at this; exact face_alpha_ne M hT d this.symm
  have hι_adj : ∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔
      (M.graph.Adj (ι u) (ι v) ∧ ¬ ((ι u = M.src d ∧ ι v = M.dst d) ∨ (ι u = M.dst d ∧ ι v = M.src d))) := by
    intro u v
    constructor
    · rintro ⟨hne, x, rfl, rfl⟩
      refine ⟨⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [hι_src] at h1; rw [hι_dst] at h2
        exact x.2.1 (hsimp.2 _ _ h1 h2)
      · rw [hι_src] at h1; rw [hι_dst] at h2
        apply x.2.2; apply hsimp.2 _ _ h1
        rw [h2, dst_def, M.α_sq]
    · rintro ⟨⟨hne, x, h1, h2⟩, hnot⟩
      refine ⟨fun h => hne (congrArg ι h), ?_⟩
      have hx : x ≠ d ∧ x ≠ M.α d := by
        refine ⟨?_, ?_⟩
        · rintro rfl; exact hnot (Or.inl ⟨h1.symm, h2.symm⟩)
        · rintro rfl; exact hnot (Or.inr ⟨h1.symm, by rw [← h2, dst_def, M.α_sq]⟩)
      exact ⟨⟨x, hx⟩, ι.injective (by rw [hι_src]; exact h1), ι.injective (by rw [hι_dst]; exact h2)⟩
  have hV_eq : (M.deleteEdge d).V = M.V := by
    dsimp only [V]; rw [numCycles_eq_card, numCycles_eq_card]; exact Fintype.card_congr ι
  have hne_D : Nonempty (DD M d) := ⟨⟨M.φ d, hdw⟩⟩
  have hconn' : (M.deleteEdge d).IsConnected := by
    refine ⟨hne_D, ?_⟩
    -- reachability in the new graph covers every old edge
    have hreach : ∀ a b : M.Vert, M.graph.Adj a b → (M.deleteEdge d).graph.Reachable (ι.symm a) (ι.symm b) := by
      intro a b hab
      by_cases hbad : (a = M.src d ∧ b = M.dst d) ∨ (a = M.dst d ∧ b = M.src d)
      · -- go around through w
        have e_sφ : M.src (M.φ d) = M.dst d := src_phi M d
        have e_d2 : M.dst (M.φ (M.φ d)) = M.src d := by rw [← src_phi, phi3 M hT]
        have huw : (M.deleteEdge d).graph.Adj (ι.symm (M.src d)) (ι.symm w) := by
          rw [hι_adj]; simp only [Equiv.apply_symm_apply]
          refine ⟨⟨(verts_ne M hT d).2.2.symm, M.α (M.φ (M.φ d)), e_d2, ?_⟩, ?_⟩
          · show M.src (M.α (M.α (M.φ (M.φ d)))) = w
            rw [M.α_sq]
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact (verts_ne M hT d).2.1 (e_sφ.trans h.symm)
            · exact hsimp.1 d h
        have hwv : (M.deleteEdge d).graph.Adj (ι.symm w) (ι.symm (M.dst d)) := by
          rw [hι_adj]; simp only [Equiv.apply_symm_apply]
          refine ⟨⟨fun h => (verts_ne M hT d).2.1 (e_sφ.trans h.symm), M.α (M.φ d), ?_, ?_⟩, ?_⟩
          · show M.dst (M.φ d) = w
            rw [← src_phi]
          · show M.src (M.α (M.α (M.φ d))) = M.dst d
            rw [M.α_sq, e_sφ]
          · rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact (verts_ne M hT d).2.2 h
            · exact (verts_ne M hT d).2.1 (e_sφ.trans h.symm)
        rcases hbad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huw.reachable.trans hwv.reachable
        · exact (huw.reachable.trans hwv.reachable).symm
      · exact (show (M.deleteEdge d).graph.Adj (ι.symm a) (ι.symm b) by
          rw [hι_adj]; simp only [Equiv.apply_symm_apply]; exact ⟨hab, hbad⟩).reachable
    have hpre : ∀ a b : M.Vert, (M.deleteEdge d).graph.Reachable (ι.symm a) (ι.symm b) := by
      intro a b
      obtain ⟨p⟩ := hg0.1.2 a b
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hreach _ _ h).trans ih
    haveI : Nonempty (M.deleteEdge d).Vert := ⟨(M.deleteEdge d).src ⟨M.φ d, hdw⟩⟩
    refine { preconnected := fun x y => ?_ }
    have := hpre (ι x) (ι y)
    simpa using this
  have hle2 := (M.deleteEdge d).euler_le_two hconn'
  let φ₁ := M.φ * Equiv.swap d (M.α d)
  have hφ1_d : φ₁ d ≠ d := by
    show M.φ (Equiv.swap d (M.α d) d) ≠ d
    rw [Equiv.swap_apply_left]
    intro h; have := congrArg M.face h; rw [face_phi] at this; exact face_alpha_ne M hT d this
  have hφ2_αd : skipElem φ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    have e1 : φ₁ (M.α d) = M.φ d := by
      show M.φ (Equiv.swap d (M.α d) (M.α d)) = M.φ d; rw [Equiv.swap_apply_right]
    rw [e1] at hval
    split_ifs at hval with hif
    · exact hdw.1 hif
    · exact hdw.2 hval
  have hF_eq_φ1 : (M.deleteEdge d).F = numCycles φ₁ := by
    change numCycles (M.deleteEdge d).φ = numCycles φ₁
    rw [M.deleteEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne φ₁ d (M.α d) (M.α_ne d) hφ1_d hφ2_αd
  have hF_eq : (M.deleteEdge d).F + 1 = M.F := by
    have hnot : ¬ M.φ.SameCycle d (M.α d) := by
      intro h; exact face_alpha_ne M hT d ((toOrbit_eq_iff M.φ d (M.α d)).2 h).symm
    have hdec := numCycles_mul_swap_of_not_sameCycle M.φ hnot
    dsimp only [φ₁] at hF_eq_φ1
    dsimp only [F] at hF_eq_φ1 ⊢
    omega
  have hE := M.deleteEdge_E d
  have hg0' : (M.deleteEdge d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have := hg0.2
    omega
  have hsimp' : (M.deleteEdge d).IsSimple := by
    constructor
    · intro x h
      have := congrArg ι h
      rw [hι_src, hι_dst] at this
      exact hsimp.1 x.1 this
    · intro x y h1 h2
      have e1 := congrArg ι h1; have e2 := congrArg ι h2
      rw [hι_src, hι_src] at e1; rw [hι_dst, hι_dst] at e2
      exact Subtype.ext (hsimp.2 _ _ e1 e2)
  exact ⟨hg0', hsimp', ι, hι_src, hι_adj⟩

end Delete
end CirclePack


-- ===== part X3 =====

/-! ## Circle packing, part X3: splitting an edge of a triangulation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

section Split
variable {D : Type} [Fintype D] (T : DartMap D)

/-- the face permutation after deleting `d`, on surviving darts -/
lemma del_phi_val (d : D) (x : DD T d) :
    ((T.deleteEdge d).φ x).1 =
      (let π := T.φ * Equiv.swap d (T.α d)
       if (if π x.1 = d then π d else π x.1) = T.α d
       then (if π (T.α d) = d then π d else π (T.α d))
       else (if π x.1 = d then π d else π x.1)) := by
  rw [T.deleteEdge_φ_eq d, skipTwo_val]

lemma del_phi_eq (d : D) (x : DD T d) (h1 : T.φ x.1 ≠ d) (h2 : T.φ x.1 ≠ T.α d) :
    ((T.deleteEdge d).φ x).1 = T.φ x.1 := by
  rw [del_phi_val]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2, if_neg h1, if_neg h2]

lemma del_phi_skip_a (hT : T.IsTriangulation) (d : D) (x : DD T d) (h : T.φ x.1 = T.α d) :
    ((T.deleteEdge d).φ x).1 = T.φ d := by
  rw [del_phi_val]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2, h,
    if_neg (T.α_ne d), if_true, Equiv.swap_apply_right, if_neg (phi_ne T hT d)]

lemma del_phi_skip_d (hT : T.IsTriangulation) (d : D) (x : DD T d) (h : T.φ x.1 = d) :
    ((T.deleteEdge d).φ x).1 = T.φ (T.α d) := by
  rw [del_phi_val]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2, h, if_true,
    Equiv.swap_apply_left, if_neg (phi_ne T hT (T.α d))]

theorem edge_split (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d : D) :
    ∃ (D' : Type) (_ : Fintype D') (T' : DartMap D') (ι : T.Vert ↪ T'.Vert),
      T'.IsTriangulation ∧ T'.V = T.V + 1 ∧
      ∀ a b, T'.graph.Adj (ι a) (ι b) ↔
        (T.graph.Adj a b ∧ ¬ ((a = T.src d ∧ b = T.dst d) ∨ (a = T.dst d ∧ b = T.src d))) := by
  obtain ⟨hg0, hs0, ι0, hι0src, hι0adj⟩ := deleteEdge_tri T hT hV4 d
  have hfα : T.face (T.α d) ≠ T.face d := face_alpha_ne T hT d
  -- the four darts of the merged face
  have m0 : T.φ (T.α d) ≠ d ∧ T.φ (T.α d) ≠ T.α d := by
    refine ⟨fun h => ?_, phi_ne T hT _⟩
    have := congrArg T.face h; rw [face_phi] at this; exact hfα this
  have m1 : T.φ (T.φ (T.α d)) ≠ d ∧ T.φ (T.φ (T.α d)) ≠ T.α d := by
    refine ⟨fun h => ?_, phi_phi_ne T hT _⟩
    have := congrArg T.face h; rw [face_phi, face_phi] at this; exact hfα this
  have m2 : T.φ d ≠ d ∧ T.φ d ≠ T.α d := by
    refine ⟨phi_ne T hT _, fun h => ?_⟩
    have := congrArg T.face h; rw [face_phi] at this; exact hfα this.symm
  have m3 : T.φ (T.φ d) ≠ d ∧ T.φ (T.φ d) ≠ T.α d := by
    refine ⟨phi_phi_ne T hT _, fun h => ?_⟩
    have := congrArg T.face h; rw [face_phi, face_phi] at this; exact hfα this.symm
  set q0 : DD T d := ⟨T.φ (T.α d), m0⟩
  set q1 : DD T d := ⟨T.φ (T.φ (T.α d)), m1⟩
  set q2 : DD T d := ⟨T.φ d, m2⟩
  set q3 : DD T d := ⟨T.φ (T.φ d), m3⟩
  have p0 : (T.deleteEdge d).φ q0 = q1 := by
    apply Subtype.ext; exact del_phi_eq T d q0 m1.1 m1.2
  have p1 : (T.deleteEdge d).φ q1 = q2 := by
    apply Subtype.ext; exact del_phi_skip_a T hT d q1 (phi3 T hT (T.α d))
  have p2 : (T.deleteEdge d).φ q2 = q3 := by
    apply Subtype.ext; exact del_phi_eq T d q2 m3.1 m3.2
  have p3 : (T.deleteEdge d).φ q3 = q0 := by
    apply Subtype.ext; exact del_phi_skip_d T hT d q3 (phi3 T hT d)
  -- sources of the four darts
  have s0 : ι0 ((T.deleteEdge d).src q0) = T.src d := by rw [hι0src]; show T.src (T.φ (T.α d)) = _; rw [src_phi]; simp [dst_def, T.α_sq]
  have s1 : ι0 ((T.deleteEdge d).src q1) = T.src (T.φ (T.φ (T.α d))) := hι0src q1
  have s2 : ι0 ((T.deleteEdge d).src q2) = T.dst d := by rw [hι0src]; exact src_phi T d
  have s3 : ι0 ((T.deleteEdge d).src q3) = T.src (T.φ (T.φ d)) := hι0src q3
  obtain ⟨n1, n2, n3⟩ := verts_ne T hT d
  obtain ⟨k1, k2, k3⟩ := verts_ne T hT (T.α d)
  have hsrcα : T.src (T.α d) = T.dst d := rfl
  have hsrcφα : T.src (T.φ (T.α d)) = T.src d := by rw [src_phi]; simp [dst_def, T.α_sq]
  have hx_u : T.src (T.φ (T.φ (T.α d))) ≠ T.src d := by rw [← hsrcφα]; exact k2.symm
  have hx_v : T.src (T.φ (T.φ (T.α d))) ≠ T.dst d := by rw [← hsrcα]; exact k3
  have hw_u : T.src (T.φ (T.φ d)) ≠ T.src d := n3
  have hw_v : T.src (T.φ (T.φ d)) ≠ T.dst d := by rw [← src_phi]; exact n2.symm
  have hw_x : T.src (T.φ (T.φ d)) ≠ T.src (T.φ (T.φ (T.α d))) := third_ne T hT hV4 d
  have huv : T.src d ≠ T.dst d := hT.2.1.1 d
  -- face lengths of (T.deleteEdge d): the merged face has length 4, all others 3
  have hV' : (T.deleteEdge d).V = T.V := by
    dsimp only [DartMap.V]; rw [numCycles_eq_card, numCycles_eq_card]; exact Fintype.card_congr ι0
  have hcardDD : Fintype.card {x : D // x ≠ d ∧ x ≠ T.α d} + 2 = Fintype.card D := by
    rw [Fintype.card_subtype]
    have hset : univ.filter (fun x : D => x ≠ d ∧ x ≠ T.α d) = (univ.erase d).erase (T.α d) := by
      ext x; simp [and_comm]
    have h2 : 2 ≤ Fintype.card D := by
      have := card_le_univ ({d, T.α d} : Finset D); rwa [card_pair (T.α_ne d).symm] at this
    rw [hset, card_erase_of_mem (mem_erase.2 ⟨T.α_ne d, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    omega
  have hquad : (T.deleteEdge d).faceLen ((T.deleteEdge d).face q0) = 4 := by
    unfold faceLen
    have hset : univ.filter (fun x => (T.deleteEdge d).face x = (T.deleteEdge d).face q0) = {q0, q1, q2, q3} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow (T.deleteEdge d).φ q0 x).1 ((toOrbit_eq_iff (T.deleteEdge d).φ q0 x).1 hx.symm)
        have hcyc : ∀ n : ℕ, ((T.deleteEdge d).φ ^ n) q0 = q0 ∨ ((T.deleteEdge d).φ ^ n) q0 = q1 ∨ ((T.deleteEdge d).φ ^ n) q0 = q2 ∨ ((T.deleteEdge d).φ ^ n) q0 = q3 := by
          intro n; induction n with
          | zero => left; rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h | h | h | h <;> rw [h]
            · right; left; exact p0
            · right; right; left; exact p1
            · right; right; right; exact p2
            · left; exact p3
        rw [← hk]; exact hcyc k
      · rintro (rfl | rfl | rfl | rfl)
        · rfl
        · rw [← p0, face_φ]
        · rw [← p1, face_φ, ← p0, face_φ]
        · rw [← p2, face_φ, ← p1, face_φ, ← p0, face_φ]
    rw [hset]
    have hface_ne : ∀ x y : DD T d, T.face x.1 ≠ T.face y.1 → x ≠ y := fun x y h hxy => h (by rw [hxy])
    have d01 : q0 ≠ q1 := fun h => phi_ne T hT _ (congrArg Subtype.val h).symm
    have d02 : q0 ≠ q2 := hface_ne _ _ (by
      show T.face (T.φ (T.α d)) ≠ T.face (T.φ d); rw [face_phi, face_phi]; exact hfα)
    have d03 : q0 ≠ q3 := hface_ne _ _ (by
      show T.face (T.φ (T.α d)) ≠ T.face (T.φ (T.φ d)); rw [face_phi, face_phi, face_phi]; exact hfα)
    have d12 : q1 ≠ q2 := hface_ne _ _ (by
      show T.face (T.φ (T.φ (T.α d))) ≠ T.face (T.φ d); rw [face_phi, face_phi, face_phi]; exact hfα)
    have d13 : q1 ≠ q3 := hface_ne _ _ (by
      show T.face (T.φ (T.φ (T.α d))) ≠ T.face (T.φ (T.φ d))
      rw [face_phi, face_phi, face_phi, face_phi]; exact hfα)
    have d23 : q2 ≠ q3 := fun h => phi_ne T hT _ (congrArg Subtype.val h).symm
    rw [card_insert_of_notMem (by simp [d01, d02, d03]), card_insert_of_notMem (by simp [d12, d13]),
      card_pair d23]
  -- step 1: a leaf at the source of q0 inside the merged face
  set M1 := (T.deleteEdge d).addLeaf q0 with hM1
  obtain ⟨hg1, hs1, ιV1, ιF1, h1src, h1ne, h1adj, h1leaf, h1face, h1none, h1φ, h1len, h1leneq⟩ :=
    (T.deleteEdge d).addLeaf_properties q0 hg0 hs0
  have hpow1 : ∀ j, j < 4 → (M1.φ ^ (j + 1)) none = some (some (((T.deleteEdge d).φ ^ j) q0)) := by
    intro j hj; exact (T.deleteEdge d).addLeaf_φ_pow q0 j (by rw [hquad]; exact hj)
  have hlenM1 : M1.faceLen (M1.face none) = 6 := by rw [h1none, h1leneq, hquad]
  have hφ1q : ((T.deleteEdge d).φ ^ 1) q0 = q1 := by simpa using p0
  have hφ2q : ((T.deleteEdge d).φ ^ 2) q0 = q2 := by simp [pow_two, Equiv.Perm.mul_apply, p0, p1]
  have hφ3q : ((T.deleteEdge d).φ ^ 3) q0 = q3 := by simp [pow_succ, Equiv.Perm.mul_apply, p0, p1, p2]
  -- old vertices in M1
  have hsrc1 : ∀ x : DD T d, M1.src (some (some x)) = ιV1 ((T.deleteEdge d).src x) := fun x => (h1src x).symm
  -- step 2: chord leaf → x
  set d₂ : Option (Option (DD T d)) := some (some q1) with hd₂
  have hd₂pow : (M1.φ ^ 2) none = d₂ := by have := hpow1 1 (by norm_num); rw [hφ1q] at this; exact this
  have hface12 : M1.face none = M1.face d₂ := by rw [← hd₂pow]; exact (toOrbit_pow M1.φ 2 none).symm
  have hsd₂ : M1.src d₂ = ιV1 ((T.deleteEdge d).src q1) := hsrc1 q1
  have hsrc12 : M1.src none ≠ M1.src d₂ := by rw [hsd₂]; exact (h1ne _).symm
  have hnadj12 : ¬ M1.graph.Adj (M1.src none) (M1.src d₂) := by
    rw [hsd₂, h1leaf]; intro h
    have := congrArg ι0 h; rw [s1, s0] at this; exact hx_u this
  set M2 := M1.addChord none d₂ with hM2
  obtain ⟨hg2, hs2, ιV2, h2src, h2d1, h2d2, h2adj, -, h2len1, h2len2, h2pow, h2w⟩ :=
    M1.addChord_properties none d₂ hg1 hs1 hface12 (by simp [hd₂]) hsrc12 hnadj12 (k₁ := 2)
      (by norm_num) (by rw [hlenM1]; norm_num) hd₂pow
  rw [hlenM1] at h2len2 h2pow h2w
  have hsrc2 : ∀ x, M2.src (some (some x)) = ιV2 (M1.src x) := fun x => (h2src x).symm
  have hsn2 : M2.src (some none) = ιV2 (M1.src none) := h2d1.symm
  -- step 3: chord leaf → v
  set d₃ : Option (Option (Option (Option (DD T d)))) := some (some (some (some q2))) with hd₃
  have hd₃pow : (M2.φ ^ 2) (some none) = d₃ := by
    have := h2pow 1 (by norm_num)
    rw [show 2 + 1 = 3 by rfl, hpow1 2 (by norm_num), hφ2q] at this
    simpa [hd₃, pow_two, Equiv.Perm.mul_apply] using this
  have hface23 : M2.face (some none) = M2.face d₃ := by
    rw [← hd₃pow]; exact (toOrbit_pow M2.φ 2 (some none)).symm
  have hsd₃ : M2.src d₃ = ιV2 (ιV1 ((T.deleteEdge d).src q2)) := by rw [hd₃, hsrc2, hsrc1]
  have hsrc23 : M2.src (some none) ≠ M2.src d₃ := by
    rw [hsn2, hsd₃]; intro h; exact h1ne _ (ιV2.injective h).symm
  have hnadj23 : ¬ M2.graph.Adj (M2.src (some none)) (M2.src d₃) := by
    rw [hsn2, hsd₃, h2adj, h1leaf, hsd₂]
    push Not
    refine ⟨fun h => ?_, fun _ h => ?_, fun h => ?_⟩
    · have := congrArg ι0 h; rw [s2, s0] at this; exact huv this.symm
    · have := congrArg ι0 (ιV1.injective h); rw [s2, s1] at this; exact hx_v this.symm
    · exact absurd h (h1ne _).symm
  set M3 := M2.addChord (some none) d₃ with hM3
  obtain ⟨hg3, hs3, ιV3, h3src, h3d1, h3d2, h3adj, -, h3len1, h3len2, h3pow, h3w⟩ :=
    M2.addChord_properties (some none) d₃ hg2 hs2 hface23 (by simp [hd₃]) hsrc23 hnadj23 (k₁ := 2)
      (by norm_num) (by rw [h2len2]; norm_num) hd₃pow
  rw [h2len2] at h3len2 h3pow h3w
  have hsrc3 : ∀ x, M3.src (some (some x)) = ιV3 (M2.src x) := fun x => (h3src x).symm
  have hsn3 : M3.src (some none) = ιV3 (M2.src (some none)) := h3d1.symm
  -- step 4: chord leaf → w
  set d₄ : Option (Option (Option (Option (Option (Option (DD T d)))))) :=
    some (some (some (some (some (some q3))))) with hd₄
  have hd₄pow : (M3.φ ^ 2) (some none) = d₄ := by
    have := h3pow 1 (by norm_num)
    rw [show 2 + 1 = 3 by rfl] at this
    have h2' := h2pow 2 (by norm_num)
    rw [show 2 + 2 = 4 by rfl] at h2'
    have h1' := hpow1 3 (by norm_num)
    rw [hφ3q] at h1'
    rw [show (3 : ℕ) = 2 + 1 from rfl, h2', show (4 : ℕ) = 3 + 1 from rfl, h1'] at this
    simpa [hd₄, pow_two, Equiv.Perm.mul_apply] using this
  have hface34 : M3.face (some none) = M3.face d₄ := by
    rw [← hd₄pow]; exact (toOrbit_pow M3.φ 2 (some none)).symm
  have hsd₄ : M3.src d₄ = ιV3 (ιV2 (ιV1 ((T.deleteEdge d).src q3))) := by rw [hd₄, hsrc3, hsrc2, hsrc1]
  have hsrc34 : M3.src (some none) ≠ M3.src d₄ := by
    rw [hsn3, hsn2, hsd₄]; intro h; exact h1ne _ (ιV2.injective (ιV3.injective h)).symm
  have hnadj34 : ¬ M3.graph.Adj (M3.src (some none)) (M3.src d₄) := by
    rw [hsn3, hsn2, hsd₄, h3adj, h2adj, h1leaf, hsn2, hsd₃, hsd₂]
    push Not
    refine ⟨⟨fun h => ?_, fun _ h => ?_, fun h => ?_⟩, fun _ h => ?_, fun h => ?_⟩
    · have := congrArg ι0 h; rw [s3, s0] at this; exact hw_u this
    · have := congrArg ι0 (ιV1.injective h); rw [s3, s1] at this; exact hw_x this
    · exact absurd h (h1ne _).symm
    · have := congrArg ι0 (ιV1.injective (ιV2.injective h)); rw [s3, s2] at this; exact hw_v this
    · exact absurd (ιV2.injective h) (h1ne _).symm
  set M4 := M3.addChord (some none) d₄ with hM4
  obtain ⟨hg4, hs4, ιV4, -, -, -, h4adj, -, -, -, -, h4w⟩ :=
    M3.addChord_properties (some none) d₄ hg3 hs3 hface34 (by simp [hd₄]) hsrc34 hnadj34 (k₁ := 2)
      (by norm_num) (by rw [h3len2]; norm_num) hd₄pow
  rw [h3len2] at h4w
  have hV4' : M4.V = T.V + 1 := by
    rw [M3.addChord_V, M2.addChord_V, M1.addChord_V, (T.deleteEdge d).addLeaf_V, hV']
  have hle3 : ∀ f : M4.Face, M4.faceLen f ≤ 3 := by
    apply faces_le_three_of_card M4 hg4 hs4 (by omega)
    have h1 := card_eq_three_F T hT
    have h2 := T.two_mul_E
    have h3 := hT.1.2
    have h4 : 2 * M4.E = _ := M4.two_mul_E
    have h5 : M4.V + M4.F = M4.E + 2 := hg4.2
    simp only [Fintype.card_option] at h4 ⊢
    omega
  have hT4 : M4.IsTriangulation := isTriangulation_of_faceLen_le_three M4 hg4 hs4 (by omega) hle3
  -- the embedding of old vertices
  let ι : T.Vert ↪ M4.Vert :=
    ι0.symm.toEmbedding.trans (ιV1.trans (ιV2.trans (ιV3.trans ιV4)).toEmbedding)
  have hιapp : ∀ v, ι v = ιV4 (ιV3 (ιV2 (ιV1 (ι0.symm v)))) := fun v => rfl
  refine ⟨_, inferInstance, M4, ι, hT4, hV4', fun a b => ?_⟩
  rw [hιapp, hιapp, h4adj, h3adj, h2adj]
  have n3 : ∀ v, ιV2 (ιV1 v) ≠ M2.src (some none) := by
    intro v h; rw [hsn2] at h; exact h1ne v (ιV2.injective h)
  have n2 : ∀ v, ιV1 v ≠ M1.src none := h1ne
  have n4 : ∀ v, ιV3 (ιV2 (ιV1 v)) ≠ M3.src (some none) := by
    intro v h; rw [hsn3] at h; exact n3 v (ιV3.injective h)
  simp only [n2, n3, n4, false_and, and_false, or_false]
  rw [addLeaf_adj_iff (T.deleteEdge d) hg0 hs0 q0 ιV1 h1src h1ne h1adj, hι0adj]
  simp only [Equiv.apply_symm_apply]

end Split
end CirclePack


-- ===== part X4 =====

/-! ## Circle packing, part X4: a triangulation in which `G` is an induced subgraph -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

theorem make_induced {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ (n : ℕ) {D : Type} [Fintype D] (T : DartMap D) (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V)
      (ι : V ↪ T.Vert) (hι : ∀ a b, G.Adj a b → T.graph.Adj (ι a) (ι b)),
      (univ.filter (fun p : V × V => T.graph.Adj (ι p.1) (ι p.2) ∧ ¬ G.Adj p.1 p.2)).card = n →
      ∃ (D' : Type) (_ : Fintype D') (T' : DartMap D') (ι' : V ↪ T'.Vert),
        T'.IsTriangulation ∧ 4 ≤ T'.V ∧ ∀ a b, T'.graph.Adj (ι' a) (ι' b) ↔ G.Adj a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D _ T hT hV4 ι hι hn
  by_cases h0 : n = 0
  · have hempty : univ.filter (fun p : V × V => T.graph.Adj (ι p.1) (ι p.2) ∧ ¬ G.Adj p.1 p.2) = ∅ :=
      card_eq_zero.1 (hn.trans h0)
    refine ⟨D, inferInstance, T, ι, hT, hV4, fun a b => ⟨fun h => ?_, hι a b⟩⟩
    by_contra hG
    have hmem : (a, b) ∈ univ.filter (fun p : V × V => T.graph.Adj (ι p.1) (ι p.2) ∧ ¬ G.Adj p.1 p.2) :=
      mem_filter.2 ⟨mem_univ _, h, hG⟩
    rw [hempty] at hmem; simp at hmem
  · obtain ⟨⟨a, b⟩, hab⟩ : (univ.filter (fun p : V × V =>
        T.graph.Adj (ι p.1) (ι p.2) ∧ ¬ G.Adj p.1 p.2)).Nonempty := by
      rw [← card_pos, hn]; omega
    simp only [mem_filter, mem_univ, true_and] at hab
    obtain ⟨⟨hne, d, hd1, hd2⟩, hG⟩ := hab
    obtain ⟨D', hD', T', ιT, hT', hV', hadj⟩ := edge_split T hT hV4 d
    set ι' := ι.trans ιT with hι'
    have hι'app : ∀ v, ι' v = ιT (ι v) := fun v => rfl
    have hι'G : ∀ a' b', G.Adj a' b' → T'.graph.Adj (ι' a') (ι' b') := by
      intro a' b' h
      rw [hι'app, hι'app, hadj, hd1, hd2]
      refine ⟨hι a' b' h, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [ι.injective h1, ι.injective h2] at h; exact hG h
      · rw [ι.injective h1, ι.injective h2] at h; exact hG h.symm
    have hsub : univ.filter (fun p : V × V => T'.graph.Adj (ι' p.1) (ι' p.2) ∧ ¬ G.Adj p.1 p.2) ⊆
        (univ.filter (fun p : V × V => T.graph.Adj (ι p.1) (ι p.2) ∧ ¬ G.Adj p.1 p.2)).erase (a, b) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
      rw [hι'app, hι'app, hadj] at hp
      refine ⟨?_, hp.1.1, hp.2⟩
      rintro rfl
      exact hp.1.2 (Or.inl ⟨hd1.symm, hd2.symm⟩)
    have hlt : (univ.filter (fun p : V × V => T'.graph.Adj (ι' p.1) (ι' p.2) ∧ ¬ G.Adj p.1 p.2)).card < n := by
      calc _ ≤ _ := card_le_card hsub
        _ < _ := by
          rw [← hn]
          exact card_erase_lt_of_mem (mem_filter.2 ⟨mem_univ _, ⟨hne, d, hd1, hd2⟩, hG⟩)
    exact ih _ hlt T' hT' (by omega) ι' hι'G rfl

end CirclePack


-- ===== part X5 =====

/-! ## Circle packing, part X5: packing of an induced subgraph of a triangulation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

lemma V_le_of_emb {D D' : Type} [Fintype D] [Fintype D'] {T : DartMap D} {T' : DartMap D'}
    (ι : T.Vert ↪ T'.Vert) : T.V ≤ T'.V := by
  rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_le_of_embedding ι

theorem packing_of_tri {V : Type} [Fintype V] (G : SimpleGraph V) {D : Type} [Fintype D]
    (T : DartMap D) (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (ι : V ↪ T.Vert)
    (hι : ∀ a b, T.graph.Adj (ι a) (ι b) ↔ G.Adj a b) :
    ∃ (c : V → ℂ) (r : V → ℝ), (∀ v, 0 < r v) ∧
      (∀ u v, u ≠ v → r u + r v ≤ ‖c u - c v‖) ∧
      (∀ u v, u ≠ v → (‖c u - c v‖ = r u + r v ↔ G.Adj u v)) := by
  obtain ⟨d0⟩ := hT.1.1.1
  obtain ⟨D1, _, T1, ι1, s1, d1, hT1, hs1, ha1, hd1, hφd1, hφφd1⟩ := stellar T hT (by omega) d0
  have hV1 : 4 ≤ T1.V := le_trans hV4 (V_le_of_emb ι1)
  obtain ⟨D2, _, T2, ι2, s2, d2, hT2, hs2, ha2, hd2, hφd2, hφφd2⟩ := stellar T1 hT1 (by omega) d1
  have hV2 : 4 ≤ T2.V := le_trans hV1 (V_le_of_emb ι2)
  obtain ⟨D3, _, T3, ι3, s3, d3, hT3, hs3, ha3, hd3, hφd3, hφφd3⟩ := stellar T2 hT2 (by omega) d2
  set κ : V ↪ T3.Vert := ι.trans (ι1.trans (ι2.trans ι3)) with hκ
  have hκapp : ∀ v, κ v = ι3 (ι2 (ι1 (ι v))) := fun v => rfl
  -- all images are inner for the outer face of d3
  have hinner : ∀ v, inn (T3.face d3) (κ v) := by
    intro v x hx hxo
    rcases vert_of_face hT3 d3 x hxo with h | h | h
    · rw [hx, hd3, hκapp] at h; exact hs3 _ h
    · rw [hx, hφd3, hφφd2, hd1, hκapp] at h
      exact hs1 (ι v) (ι2.injective (ι3.injective h))
    · rw [hx, hφφd3, hd2, hκapp] at h
      exact hs2 (ι1 (ι v)) (ι3.injective h)
  obtain ⟨c, r, hr, hdisj, hiff⟩ := packing_tri hT3 d3
  refine ⟨fun v => c (κ v), fun v => r (κ v), fun v => hr _, fun u v huv => ?_, fun u v huv => ?_⟩
  · exact hdisj _ _ (hinner u) (hinner v) (fun h => huv (κ.injective h))
  · rw [hiff _ _ (hinner u) (hinner v) (fun h => huv (κ.injective h)), hκapp, hκapp, ha3, ha2, ha1, hι]

end CirclePack


-- ===== part A =====

/-! ## Circle packing, part A: from a straight-line drawing to the coin graph representation -/

namespace CirclePack
open FaryProof FaryProof.DartMap FaryProof.PermCycles Finset
open scoped Classical

/-- local copy of the statement's straight-line drawing -/
def SLD {V : Type*} (G : SimpleGraph V) (f : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective f ∧
  (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → f v ∉ segment ℝ (f a) (f b)) ∧
  (∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    segment ℝ (f a) (f b) ∩ segment ℝ (f c) (f d) ⊆ f '' ({a, b} ∩ {c, d} : Set V))

/-- the segment path between two points -/
noncomputable def segPath (p q : EuclideanSpace ℝ (Fin 2)) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun t => AffineMap.lineMap p q (t : ℝ), by fun_prop⟩

lemma segPath_apply (p q : EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    segPath p q t = AffineMap.lineMap p q (t : ℝ) := rfl

lemma lineMap_inj {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) {s t : ℝ}
    (hst : AffineMap.lineMap p q s = AffineMap.lineMap p q t) : s = t := by
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hst
  have : (s - t) • (q -ᵥ p) = 0 := by
    rw [sub_smul]; rw [vadd_right_cancel_iff] at hst; rw [hst, sub_self]
  rcases smul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd (vsub_eq_zero_iff_eq.1 h1).symm h

lemma lineMap_mem_segment (p q : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    AffineMap.lineMap p q t ∈ segment ℝ p q := by
  rw [segment_eq_image_lineMap]; exact ⟨t, ⟨h0, h1⟩, rfl⟩

theorem topo_of_straight {V : Type} (G : SimpleGraph V) (f : V → EuclideanSpace ℝ (Fin 2))
    (hf : SLD G f) : TopoPlanar G := by
  obtain ⟨hinj, hv, he⟩ := hf
  -- an ordered representative of each edge
  let rp : G.edgeSet → V × V := fun e => Quot.out e.1
  have hrp : ∀ e : G.edgeSet, s((rp e).1, (rp e).2) = e.1 := fun e => Quot.out_eq e.1
  have hadj : ∀ e : G.edgeSet, G.Adj (rp e).1 (rp e).2 := by
    intro e; have := e.2; rw [← hrp e] at this; exact this
  have hne : ∀ e : G.edgeSet, f (rp e).1 ≠ f (rp e).2 := fun e h => (hadj e).ne (hinj h)
  refine ⟨f, fun e => segPath (f (rp e).1) (f (rp e).2), hinj, ?_, ?_, ?_, ?_⟩
  · intro e s t h
    apply Subtype.ext
    exact lineMap_inj (hne e) h
  · intro e
    rw [← hrp e]
    simp [segPath_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  · intro e t ht v hvt
    rw [segPath_apply] at hvt
    by_cases hva : v = (rp e).1
    · subst hva
      have := lineMap_inj (hne e) (hvt.trans (AffineMap.lineMap_apply_zero _ _).symm)
      exact absurd this (ne_of_gt ht.1)
    by_cases hvb : v = (rp e).2
    · subst hvb
      have := lineMap_inj (hne e) (hvt.trans (AffineMap.lineMap_apply_one _ _).symm)
      exact absurd this (ne_of_lt ht.2)
    exact hv _ _ v (hadj e) hva hvb (hvt ▸ lineMap_mem_segment _ _ ht.1.le ht.2.le)
  · intro e e' hee s t hs ht hst
    rw [segPath_apply, segPath_apply] at hst
    have hs2 : s(( rp e).1, (rp e).2) ≠ s((rp e').1, (rp e').2) := by
      rw [hrp, hrp]; intro h; exact hee (Subtype.ext h)
    have hmem := he _ _ _ _ (hadj e) (hadj e') hs2
      ⟨lineMap_mem_segment _ _ hs.1.le hs.2.le, hst ▸ lineMap_mem_segment _ _ ht.1.le ht.2.le⟩
    obtain ⟨c, ⟨hc1, -⟩, hc⟩ := hmem
    rcases hc1 with rfl | rfl
    · have := lineMap_inj (hne e) (hc.symm.trans (AffineMap.lineMap_apply_zero _ _).symm)
      exact absurd this (ne_of_gt hs.1)
    · have := lineMap_inj (hne e) (hc.symm.trans (AffineMap.lineMap_apply_one _ _).symm)
      exact absurd this (ne_of_lt hs.2)

/-- at most two vertices -/
theorem small_case {V : Type} [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V ≤ 2) :
    ∃ (c : V → ℂ) (r : V → ℝ), (∀ v, 0 < r v) ∧
      (∀ u v, u ≠ v → r u + r v ≤ ‖c u - c v‖) ∧
      (∀ u v, u ≠ v → (‖c u - c v‖ = r u + r v ↔ G.Adj u v)) := by
  set e := Fintype.equivFin V
  set k : ℝ := if (∃ u w, u ≠ w ∧ G.Adj u w) then 2 else 3 with hk
  have hpair : ∀ u w : V, u ≠ w → ‖((k : ℂ) * ((e u : ℕ) : ℂ)) - (k : ℂ) * ((e w : ℕ) : ℂ)‖ = k := by
    intro u w huw
    have hu : (e u : ℕ) < 2 := lt_of_lt_of_le (e u).2 hV
    have hw : (e w : ℕ) < 2 := lt_of_lt_of_le (e w).2 hV
    have hne : (e u : ℕ) ≠ e w := fun h => huw (e.injective (Fin.ext h))
    have hk0 : 0 ≤ k := by rw [hk]; split_ifs <;> norm_num
    rcases (by omega : ((e u : ℕ) = 0 ∧ (e w : ℕ) = 1) ∨ ((e u : ℕ) = 1 ∧ (e w : ℕ) = 0)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [Complex.norm_real, abs_of_nonneg hk0]
    · rw [h1, h2]; simp [Complex.norm_real, abs_of_nonneg hk0]
  have honly : ∀ u w u' w' : V, u ≠ w → u' ≠ w' → (u' = u ∧ w' = w) ∨ (u' = w ∧ w' = u) := by
    intro u w u' w' huw hu'w'
    have hu : (e u : ℕ) < 2 := lt_of_lt_of_le (e u).2 hV
    have hw : (e w : ℕ) < 2 := lt_of_lt_of_le (e w).2 hV
    have hu' : (e u' : ℕ) < 2 := lt_of_lt_of_le (e u').2 hV
    have hw' : (e w' : ℕ) < 2 := lt_of_lt_of_le (e w').2 hV
    have h1 : (e u : ℕ) ≠ e w := fun h => huw (e.injective (Fin.ext h))
    have h2 : (e u' : ℕ) ≠ e w' := fun h => hu'w' (e.injective (Fin.ext h))
    have eq : ∀ a b : V, (e a : ℕ) = e b → a = b := fun a b h => e.injective (Fin.ext h)
    rcases (by omega : ((e u' : ℕ) = e u ∧ (e w' : ℕ) = e w) ∨ ((e u' : ℕ) = e w ∧ (e w' : ℕ) = e u)) with
      ⟨a, b⟩ | ⟨a, b⟩
    · left; exact ⟨eq _ _ a, eq _ _ b⟩
    · right; exact ⟨eq _ _ a, eq _ _ b⟩
  refine ⟨fun v => (k : ℂ) * ((e v : ℕ) : ℂ), fun _ => 1, fun _ => one_pos, fun u w huw => ?_,
    fun u w huw => ?_⟩
  · rw [hpair u w huw, hk]; split_ifs <;> norm_num
  · rw [hpair u w huw, hk]
    constructor
    · intro h
      split_ifs at h with hex
      · obtain ⟨u', w', hu'w', hadj⟩ := hex
        rcases honly u w u' w' huw hu'w' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · norm_num at h
    · intro h; rw [if_pos ⟨u, w, huw, h⟩]; norm_num

/-- the coin graph theorem for straight-line drawings, in the complex plane -/
theorem koebe_complex {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → EuclideanSpace ℝ (Fin 2))
    (hf : SLD G f) :
    ∃ (c : V → ℂ) (r : V → ℝ), (∀ v, 0 < r v) ∧
      (∀ u v, u ≠ v → r u + r v ≤ ‖c u - c v‖) ∧
      (∀ u v, u ≠ v → (‖c u - c v‖ = r u + r v ↔ G.Adj u v)) := by
  by_cases hV2 : Fintype.card V ≤ 2
  · exact small_case G hV2
  have hV3 : 3 ≤ Fintype.card V := by omega
  obtain ⟨r, ⟨MM⟩⟩ := exists_grid_minor (topo_of_straight G f hf)
  obtain ⟨D₁, _, M₁, hg0₁, e₁, he₁⟩ := Triangulate.exists_genusZero_of_minorModel hV3 MM
  have hM₁V : 3 ≤ M₁.V := by
    rw [DartMap.V, numCycles_eq_card, ← Fintype.card_congr e₁]; exact hV3
  obtain ⟨D₂, _, M₂, hg0₂, hsimp₂, e₂, he₂⟩ := Triangulate.exists_simple_genusZero M₁ hg0₁ hM₁V
  have hM₂V : 3 ≤ M₂.V := by
    rw [DartMap.V, numCycles_eq_card, ← Fintype.card_congr e₂]
    rw [DartMap.V, numCycles_eq_card] at hM₁V; exact hM₁V
  obtain ⟨D₃, _, T, hT, ι, hι⟩ := Triangulate.exists_triangulation_containing M₂ hg0₂ hsimp₂ hM₂V
  have hTV : 3 ≤ T.V := by
    rw [DartMap.V, numCycles_eq_card]
    rw [DartMap.V, numCycles_eq_card] at hM₂V
    exact hM₂V.trans (Fintype.card_le_of_injective ι ι.injective)
  -- one stellar subdivision makes at least four vertices
  obtain ⟨d00⟩ := hT.1.1.1
  obtain ⟨D₄, _, T4, ι4, s4, -, hT4, hs4, ha4, -, -, -⟩ := stellar T hT hTV d00
  have hT4V : 4 ≤ T4.V := by
    have h1 : T.V < T4.V := by
      rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card]
      exact Fintype.card_lt_of_injective_of_notMem ι4 ι4.injective (b := s4)
        (by rintro ⟨v, hv⟩; exact hs4 v hv)
    omega
  set ι0 : V ↪ T4.Vert := e₁.toEmbedding.trans (e₂.toEmbedding.trans (ι.trans ι4)) with hι0
  have hι0G : ∀ a b, G.Adj a b → T4.graph.Adj (ι0 a) (ι0 b) := by
    intro a b h
    show T4.graph.Adj (ι4 (ι (e₂ (e₁ a)))) (ι4 (ι (e₂ (e₁ b))))
    rw [ha4]; exact hι _ _ ((he₂ _ _).1 (he₁ a b h))
  obtain ⟨D', _, T', ι', hT', hV', hiff⟩ := make_induced G _ T4 hT4 hT4V ι0 hι0G rfl
  exact packing_of_tri G T' hT' hV' ι' hiff

end CirclePack


theorem OMA.solution : type_of% @OMA.S_mo_211782.main := by
  intro V _ G hG
  obtain ⟨f, hf⟩ := hG
  obtain ⟨c, r, hr, h1, h2⟩ := CirclePack.koebe_complex G f hf
  have hd : ∀ u v, dist (Complex.orthonormalBasisOneI.repr (c u))
      (Complex.orthonormalBasisOneI.repr (c v)) = ‖c u - c v‖ := by
    intro u v
    rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  refine ⟨fun v => Complex.orthonormalBasisOneI.repr (c v), r, hr, fun u v huv => ?_,
    fun u v huv => ?_⟩
  · rw [hd]; exact h1 u v huv
  · rw [hd]; exact h2 u v huv
