import OMAStatements.S_mo_429553

open OMA.S_mo_429553

/-!
# A complete local isometry which is not a covering

The problem is MathOverflow 429553 (https://mathoverflow.net/q/429553),
on Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*,
I.3.28 and I.3.30(2). The formal statement and definitions come from
OMAStatements.S_mo_429553. We use the statement only to specify the type.

## The obstruction

We construct a bounded, complete, uniquely geodesic, locally contractible
space X with a distinguished point o. Upstairs, one can reach points
y₀,y₁,… above o with yₙ ≠ yₙ₊₁ and paths from yₙ to yₙ₊₁ of lengths tending
to zero. If a ball around o were evenly covered, a sufficiently short
such path would lie over the ball and have constant sheet coordinate.
Its endpoints would be equal. This is the contradiction in Marks.failure.

There are two issues. The marks that distinguish the sheets must be able
to travel arbitrarily far, while they must stay bounded along any path
of finite length. Also, unique geodesics must coexist with contractions
of neighborhoods. We first solve the transport problem on a compact
auxiliary space B, then enlarge B in a way that preserves the transport.

## Tilings, heights and loops

In Tiling, a point of B is a tiling of the positive ray by lengths
1+uᵢ, indexed from zero, with 0 ≤ uᵢ ≤ 1. A tile of length two splits
into two unit tiles. Normalize by splitting every such tile. Write pᵢ
for the left endpoint of tile i in a raw tiling. A move costs r if
  |pᵢ₊₁ − p'ᵢ₊₁| ≤ r wᵢ    for every i,
  wᵢ = (i+1)(1+log(i+1)).
Take the infimum of total costs along finite chains of moves, allowing
a change of representative at every junction. Short chains track each
tile of length strictly between one and two by its position and length.
This separates distinct normalized tilings. Uniform control of the tail
makes the quotient map from the compact cube continuous. A chain can
be cut at any cost by linear interpolation of a move. Compactness gives
exact intermediate points and a maximal partial geodesic fills the interval.

To contract locally, clamp the first several tile parameters to their
values at the center. More precisely, apply the same continuous function
of one parameter to every tile, interpolating from the identity. It fixes
0 and 1 and is locally constant at the end of the deformation around all
the finitely many relevant parameter values in representatives of the
center. Compactness gives a neighborhood on which the resulting normalized
prefix is fixed. Preserve all but its last tile and shorten that tile to
a unit. Grow the unit to length two, split it, and repeat on the second
unit in successively halved times. The tail estimate gives a continuous
deformation to a fixed tiling (slide_limit and contract).

A mark at physical position s ≥ 0 has height H(s) = log(1+log(s+1)).
A move preserves the tile index and the fraction along the tile. Splitting
preserves the physical position. The weight wᵢ bounds displacement per
unit cost on tile i, and s ≥ i there, so height increases by at most the
cost (H_step). Negative heights are left fixed. At bounded height a finite
prefix suffices. The position after clamping, using the same fractional
coordinate, gives an injective label on each fiber. Sufficiently short
journeys near a fixed tiling preserve this label. Compactness gives a
uniform radius for each height bound. Thus near-minimal chains determine
consistent local transport, including the composition law on small triples.

Beginning at the all-unit tiling, grow tile n from length one to length
two. This is a loop of speed at most 1/wₙ, since its final tile splits.
The mark at n+1 moves to n+2. The endpoints of these successive transports
match, so starting with height H(1) we reach all the required heights.

## Enlarging the base

Enlarge uses a set of formal names for points and Zorn's lemma on partial
constructions (scenes). Each point remembers the complete initial segment
of the construction ending at its birth. A chain has an upper bound by
union. A maximal scene must be complete, must supply a designated segment
for each pair, and must supply the cone operations below. Each missing
property would give a strict extension.

The distance is d = b+c, where b and c satisfy the triangle inequality
separately and c separates points. A projection π to B is nonexpanding
for b. Start on B with b its original distance and c = b/(1+b). Keep b ≤ 1
and c-distance to a fixed original point ≤ 2. A triple of distinct points
with c(x,y)+c(y,z)=c(x,z) must lie on one designated segment. These segments
have constant speed for both costs, and two distinct segments share at
most one point. Hence once all pairs are served, every geodesic must
coincide with the designated one. A ball of radius 6 is the entire space.

For both kinds of attachment, use a common random replacement R of new
points by old points. Old points are fixed. All expectations for a triple
are finite weighted sums (Draw, Roll and Plan). Set
  b'(x,y) = max(E b(Rx,Ry), dist(πx,πy)),
  c'(x,y) = E c(Rx,Ry) + e(x,y)
for a pseudometric e vanishing on old pairs. In particular the expected
old d-distance and expected old c-triangle defect are bounded by the
corresponding new quantities.

* Bridge attaches an interval for a pair on no common segment. Project
  it along a geodesic in B. Take e = 0. Replace parameter t by the right
  endpoint with probability t and otherwise the left, using the same
  threshold for all points. This gives the correct speeds. Distances in c
  to an old point are affine interpolations, bounded below by
  min(t,1-t) times the c-length. The equality cases give precisely the
  required segment property.

* Cone attaches, for each anchor a and precision k, a deformation of the
  earlier space whose time-one value depends only on πx. At time t keep
  x with probability 1−t. Otherwise use a common draw concentrated at a,
  giving a small positive weight also to each of three original points.
  Use e equal to a small multiple of ρ/(1+ρ), with ρ the sum of two cone
  distances. A cone distance on radii r,s and base distance D is
  5|r−s|+min(r,s)D. Use radii t over B and min(t,1−t) over the earlier
  space. Strict subadditivity excludes equality when both consecutive
  ρ-distances are positive. With only a new outside point, equality
  would put the three reference points on one segment. The two-sided
  bounds in Cone.bounds also give completeness and continuity.

## Why completion preserves the segment property

At each earlier complete stage A, keep a penalty for each finite nonempty
F ⊆ A. Initially it is distance to F. Extend it by expectation at each
attachment and by continuity at completion. These penalties are nonnegative
and 1-Lipschitz. At any fixed point one can make the penalty arbitrarily
small by choosing F suitably. A cost consisting of any finite nonnegative
weighted sum of such penalties on a triple, plus a nonnegative multiple
of its c-defect or of a pair's c-distance, can be achieved up to arbitrary
error by a triple in A (Reflects.descend). This follows by averaging, and
passes to limits because each test involves only finitely many terms.

For zero defect in the completion, approximate the three points to within
δ by anchors in one earlier stage. Penalize distance to the anchors first.
At scale i > 0 choose finite sets with penalty at most δ/4^i on the given
points and weight 2^i. At horizon n include scales through n and weight
the defect by 2^n. Descent gives triples of total cost at most 7δ. At each
fixed scale i the tail is within 7δ/2^i of the chosen finite sets. Extract
a convergent subsequence in the complete stage. The limit has zero defect
and is within 8δ of the given points (Close.project). The pair version
shows that c still separates points.

For a distinct limiting triple, fix an old point very near its middle.
All sufficiently accurate exact triples are in that point's complete
initial segment. Indeed their two sublengths exceed the middle's c-distance
to the fixed point, which is impossible on a segment born later by the
lower bound in Bridge. Closedness now puts the limiting triple there too.

## Contraction and the total space

Over a small contraction in B, use a locally finite bump covering of
positive time times the neighborhood. At (t,y) each active bump selects
a cone with anchor within rt of y and error 1/(k+1) < rt. Apply the
active cones in order of birth, starting over the desired point z in B.
Some bump is one, so comparison with the earliest anchor bounds the final
distance to y by 7rt + 2 dist(z,πy), independently of the number of bumps.
This ensures joint continuity at time zero. Prescribe a single cone at
time one to obtain a constant endpoint (Good.contract).

Pull transport back along π. The original B embeds with Lipschitz constant
2, so the short loops still give arbitrarily short journeys. Take Y to be
the points reachable by finite local moves from the initial mark, with
distance the infimum of summed projected distances. Moves lift geodesics.
The height bound makes every Cauchy sequence eventually lie in one chart,
giving completeness. Projection is a local isometry, so subdivision gives
the required length inequality, including for paths of infinite length.

Library ingredients are from Mathlib, in particular eVariationOn, the unit
interval subdivision lemma, zorn_subset_nonempty and
exists_maximal_of_nonempty_chains_bounded, CompactSpace.tendsto_subseq,
UniformSpace.Completion and BumpCovering.exists_isSubordinate.
-/

open Set Filter Topology Metric
open scoped unitInterval NNReal ENNReal
noncomputable section

/- Length estimates use Mathlib.Topology.EMetricSpace.BoundedVariation,
   Path.trans and the subdivision lemma in Mathlib.Topology.UnitInterval. -/
section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

private lemma speed_length {f : I → X} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i j, dist (f i) (f j) ≤ r * dist i j) :
    eVariationOn f univ ≤ ENNReal.ofReal r := by
  have hl : LipschitzWith ⟨r, hr⟩ f := LipschitzWith.of_dist_le_mul hf
  have hi : eVariationOn (@id I) univ ≤ ENNReal.ofReal 1 := by
    have h : eVariationOn (fun t : I => (t : ℝ)) univ ≤ eVariationOn (@id ℝ) (Icc 0 1) :=
      eVariationOn.comp_le_of_monotoneOn id (fun u : I => (u : ℝ)) (fun _ _ _ _ h => h)
        (fun u _ => u.property)
    rw [eVariationOn_id_Icc, sub_zero] at h
    exact h
  have h := (hl.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ id univ)).trans
    (mul_le_mul_of_nonneg_left hi zero_le)
  rw [ENNReal.ofReal_eq_coe_nnreal hr]
  rw [ENNReal.ofReal_one, mul_one] at h
  exact h

private lemma trans_length {x y z : Y} (f : Path x y) (g : Path y z) :
    eVariationOn (f.trans g : I → Y) univ ≤
    eVariationOn (f : I → Y) univ + eVariationOn (g : I → Y) univ := by
  let m : I := ⟨1/2, by constructor <;> norm_num⟩
  let L : I → I := fun t => ⟨min (2*t.val) 1,
    le_min (by have := t.property.1; linarith) zero_le_one, min_le_right ..⟩
  let R : I → I := fun t => ⟨max (2*t.val - 1) 0, le_max_right ..,
    max_le (by have := t.property.2; linarith) zero_le_one⟩
  have hL : Monotone L := fun i j h =>
    min_le_min (mul_le_mul_of_nonneg_left (show i.val ≤ j.val from h) (by norm_num : (0:ℝ) ≤ 2)) le_rfl
  have hR : Monotone R := fun i j h => max_le_max
    (sub_le_sub (mul_le_mul_of_nonneg_left (show i.val ≤ j.val from h) (by norm_num : (0:ℝ) ≤ 2)) le_rfl) le_rfl
  have eL : EqOn (f.trans g : I → Y) (f ∘ L) (Iic m) := by
    intro t ht
    change t.val ≤ 1/2 at ht
    rw [Path.trans_apply, dif_pos ht, Function.comp_apply]
    exact congrArg f (Subtype.ext (min_eq_left (by linarith : 2*t.val ≤ 1)).symm)
  have eR : EqOn (f.trans g : I → Y) (g ∘ R) (Ici m) := by
    intro t ht
    change 1/2 ≤ t.val at ht
    rw [Path.trans_apply, Function.comp_apply]
    split
    · rename_i h
      rw [show (⟨2*t.val, by constructor <;> linarith [t.property.1]⟩ : I) = 1 from Subtype.ext (by change 2*t.val = 1; linarith),
        show R t = 0 from Subtype.ext (max_eq_right (by linarith : 2*t.val-1 ≤ 0)), f.target, g.source]
    · exact congrArg g (Subtype.ext (max_eq_left (by linarith : 0 ≤ 2*t.val-1)).symm)
  rw [← Iic_union_Ici (a := m), eVariationOn.union _ isGreatest_Iic isLeast_Ici,
    eVariationOn.congr eL, eVariationOn.congr eR, Iic_union_Ici]
  exact add_le_add (eVariationOn.comp_le_of_monotoneOn f L (hL.monotoneOn _) (mapsTo_univ ..))
    (eVariationOn.comp_le_of_monotoneOn g R (hR.monotoneOn _) (mapsTo_univ ..))

private lemma variation_projection (p : Y → X)
    (h : ∀ a : Y, ∃ U : Set Y, IsOpen U ∧ a ∈ U ∧
      ∀ b ∈ U, ∀ c ∈ U, dist b c = dist (p b) (p c))
    {f : I → Y} (hf : Continuous f) :
    eVariationOn f univ ≤ eVariationOn (p ∘ f) univ := by
  choose U hU hu he using h
  obtain ⟨t, ht, hm, ⟨n, hn⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun a => (hU a).preimage hf) (fun s _ => mem_iUnion.mpr ⟨f s, hu _⟩)
  rw [unitInterval.univ_eq_Icc, ← ht, ← hn n le_rfl,
    ← eVariationOn.sum' f hm, ← eVariationOn.sum' (p ∘ f) hm]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨a, ha⟩ := hc i
  refine iSup_le fun ⟨k, u, hm', hu'⟩ => ?_
  apply le_trans _ (eVariationOn.sum_le (n := k) hm' hu')
  apply Finset.sum_le_sum
  intro j _
  simp only [Function.comp_apply, edist_dist, he _ _ (ha (hu' (j+1))) _ (ha (hu' j))]
  exact le_rfl

end


/-- A finite sequence of allowed moves, costed in the base metric. -/
private inductive Journey {E X : Type} [MetricSpace X] (p : E → X) (L : E → E → Prop) :
    E → E → ℝ → Prop
  | stay (a) : Journey p L a a 0
  | move {a b} : L a b → Journey p L a b (dist (p a) (p b))
  | join {a b c r s} : Journey p L a b r → Journey p L b c s → Journey p L a c (r+s)

/-- Local data on a set of possible marks. No topology or metric upstairs
is assumed. Uniformity is needed only at bounded height. -/
private structure Marks (X E : Type) [MetricSpace X] where
  p : E → X
  L : E → E → Prop
  rev : ∀ {a b}, L a b → L b a
  segment : ∀ {a b}, L a b → ∃ f : I → E, f 0 = a ∧ f 1 = b ∧
    ∀ i j, L (f i) (f j) ∧ dist (p (f i)) (p (f j)) = dist (p a) (p b) * dist i j
  height : E → ℝ
  rise : ∀ {a b}, L a b → height b ≤ height a + dist (p a) (p b)
  charts : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ a, height a ≤ M →
    (∀ x, dist x (p a) < r → ∃ b, p b = x ∧ L a b) ∧
    ∀ b t, Journey p L a b t → t < r → p b = p a → b = a

namespace Marks
variable {X E : Type} [MetricSpace X] (D : Marks X E)

private lemma cost {a b r} (h : Journey D.p D.L a b r) :
    dist (D.p a) (D.p b) ≤ r ∧ D.height b ≤ D.height a + r := by
  induction h with
  | stay => simp
  | move h => exact ⟨le_rfl, D.rise h⟩
  | join h k ih ik =>
    exact ⟨(dist_triangle _ _ _).trans (add_le_add ih.1 ik.1), by linarith [ih.2, ik.2]⟩

private lemma reverse {a b r} (h : Journey D.p D.L a b r) : Journey D.p D.L b a r := by
  induction h with
  | stay => exact .stay _
  | move h => rw [dist_comm]; exact .move (D.rev h)
  | join _ _ ih ik => rw [add_comm]; exact .join ik ih

private structure Leaf (o : E) where
  pt : E
  access : ∃ r, Journey D.p D.L o pt r

variable {D} {o : E}
private lemma ext {a b : D.Leaf o} (h : a.pt = b.pt) : a = b := by
  cases a; cases b; congr

private def paths (a b : D.Leaf o) : Set ℝ := {r | Journey D.p D.L a.pt b.pt r}

private lemma exists_path (a b : D.Leaf o) : (paths a b).Nonempty := by
  obtain ⟨r, hr⟩ := a.access
  obtain ⟨s, hs⟩ := b.access
  exact ⟨r+s, (D.reverse hr).join hs⟩

private lemma paths_bdd (a b : D.Leaf o) : BddBelow (paths a b) :=
  ⟨_, fun _ h => (D.cost h).1⟩

private lemma get_path {a b : D.Leaf o} {r : ℝ} (h : sInf (paths a b) < r) :
    ∃ t, Journey D.p D.L a.pt b.pt t ∧ t < r :=
  exists_lt_of_csInf_lt (exists_path a b) h

private lemma inf_le {a b : D.Leaf o} {r} (h : Journey D.p D.L a.pt b.pt r) :
    sInf (paths a b) ≤ r := csInf_le (paths_bdd a b) h

private instance leafMetric : MetricSpace (D.Leaf o) where
  dist a b := sInf (paths a b)
  dist_self a := le_antisymm (inf_le (.stay _))
    (le_csInf (exists_path a a) fun _ h => dist_nonneg.trans (D.cost h).1)
  dist_comm a b := congrArg sInf (Set.ext fun _ => ⟨D.reverse, D.reverse⟩)
  dist_triangle a b c := by
    rw [← sub_le_iff_le_add]
    apply le_csInf (exists_path a b)
    intro r hr
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    apply le_csInf (exists_path b c)
    intro s hs
    rw [sub_le_iff_le_add, add_comm]
    exact inf_le (Journey.join hr hs)
  eq_of_dist_eq_zero := by
    intro a b h
    change sInf (paths a b) = 0 at h
    obtain ⟨r, hr, hc⟩ := D.charts (D.height a.pt)
    have he : D.p b.pt = D.p a.pt := by
      apply (dist_eq_zero.mp _).symm
      exact le_antisymm ((le_csInf (exists_path a b) fun _ k => (D.cost k).1).trans_eq h)
        dist_nonneg
    obtain ⟨t, ht, ht'⟩ := get_path (h.trans_lt hr)
    exact ext ((hc a.pt le_rfl).2 _ _ ht ht' he).symm


private def proj (a : D.Leaf o) := D.p a.pt

private lemma down (a b : D.Leaf o) : dist (proj a) (proj b) ≤ dist a b :=
  le_csInf (exists_path a b) fun _ h => (D.cost h).1

private lemma proj_lip : LipschitzWith 1 (proj : D.Leaf o → X) :=
  LipschitzWith.of_dist_le_mul fun a b => by simpa using down a b

private lemma height_le (a b : D.Leaf o) : D.height b.pt ≤ D.height a.pt + dist a b := by
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_csInf (exists_path a b) fun _ h =>
    sub_le_iff_le_add.mpr (by linarith [(D.cost h).2])

private lemma near_of_move {a b : D.Leaf o} (h : D.L a.pt b.pt) :
    dist a b = dist (proj a) (proj b) :=
  le_antisymm (inf_le (.move h)) (down _ _)

private lemma advance (a : D.Leaf o) {b : E} (h : D.L a.pt b) :
    ∃ t, Journey D.p D.L o b t := by
  obtain ⟨r, hr⟩ := a.access
  exact ⟨_, hr.join (.move h)⟩

private lemma neighborhoods (D : Marks X E) (o : E) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : D.Leaf o, D.height a.pt ≤ M →
      (∀ x, dist x (proj a) < δ → ∃ b : D.Leaf o, proj b = x ∧ dist b a < δ) ∧
      ∀ b ∈ ball a δ, ∀ c ∈ ball a δ, dist b c = dist (proj b) (proj c) := by
  obtain ⟨r, hr, hc⟩ := D.charts (M+1)
  let δ := min 1 (r/5)
  have hδ : 0 < δ := by unfold δ; positivity
  have h5 : 5*δ ≤ r := by linarith [show δ ≤ r/5 from min_le_right ..]
  refine ⟨δ, hδ, fun a ha => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨b, hb, h⟩ := (hc a.pt (by linarith)).1 x (lt_trans hx (by linarith))
    let b' : D.Leaf o := ⟨b, advance a h⟩
    refine ⟨b', hb, ?_⟩
    rw [dist_comm, near_of_move (show D.L a.pt b'.pt from h),
      show proj b' = x from hb, dist_comm]
    exact hx
  intro b hb c hc'
  have hba := mem_ball.mp hb
  have hca := mem_ball.mp hc'
  have hbc : dist b c < 2*δ := by linarith [dist_triangle_right b c a]
  have hbM : D.height b.pt ≤ M+1 := by
    linarith [height_le a b, dist_comm a b, show δ ≤ 1 from min_le_left ..]
  have hcM : D.height c.pt ≤ M+1 := by
    linarith [height_le a c, dist_comm a c, show δ ≤ 1 from min_le_left ..]
  have hx := (down b c).trans_lt hbc
  obtain ⟨e, he, hbe⟩ := (hc b.pt hbM).1 (proj c) (by
    change dist (proj c) (proj b) < r
    rw [dist_comm]; linarith)
  obtain ⟨t, ht, ht'⟩ := get_path (a := b) (b := c) hbc
  have hec : e = c.pt := (hc c.pt hcM).2 _ _ ((D.reverse ht).join (.move hbe))
    (by rw [he]; change t + dist (proj b) (proj c) < r; linarith) he
  exact near_of_move (hec ▸ hbe)

private lemma local_isometry (a : D.Leaf o) :
    ∃ U : Set (D.Leaf o), IsOpen U ∧ a ∈ U ∧
      ∀ b ∈ U, ∀ c ∈ U, dist b c = dist (proj b) (proj c) := by
  obtain ⟨δ, hδ, h⟩ := D.neighborhoods o (D.height a.pt)
  exact ⟨_, isOpen_ball, mem_ball_self hδ, (h a le_rfl).2⟩

private lemma local_homeo : IsLocalHomeomorph (proj : D.Leaf o → X) := by
  have ho : IsOpenMap (proj : D.Leaf o → X) := by
    intro U hu
    rw [Metric.isOpen_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs, hU⟩ := Metric.isOpen_iff.mp hu a ha
    obtain ⟨δ, hδ, h⟩ := D.neighborhoods o (D.height a.pt)
    refine ⟨min s δ, lt_min hs hδ, fun x hx => ?_⟩
    obtain ⟨hxs, hxd⟩ := lt_min_iff.mp (mem_ball.mp hx)
    obtain ⟨b, hb, hba⟩ := (h a le_rfl).1 x hxd
    refine ⟨b, hU ?_, hb⟩
    rw [mem_ball, (h a le_rfl).2 b hba a (mem_ball_self hδ), hb]
    exact hxs
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun a => ?_
  obtain ⟨U, hu, ha, he⟩ := local_isometry a
  refine ⟨U, hu.mem_nhds ha, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (proj_lip.continuous.comp continuous_subtype_val) ?_ (ho.comp hu.isOpenMap_subtype_val)⟩
  intro b c h
  apply Subtype.ext
  exact dist_eq_zero.mp ((he b.val b.property c.val c.property).trans (dist_eq_zero.mpr h))


private lemma complete [CompleteSpace X] : CompleteSpace (D.Leaf o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (proj_lip.cauchySeq_comp hu)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hu 1 one_pos
  obtain ⟨δ, hδ, h⟩ := D.neighborhoods o (D.height (u N).pt + 1)
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu δ hδ
  obtain ⟨n, hn, hk, hn'⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop K).and (hx.eventually (ball_mem_nhds x hδ)))).exists
  have hnM : D.height (u n).pt ≤ D.height (u N).pt + 1 :=
    (height_le _ _).trans (add_le_add le_rfl (by rw [dist_comm]; exact (hN n hn).le))
  obtain ⟨a, ha, ha'⟩ := (h _ hnM).1 x (by rw [dist_comm]; exact hn')
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop K, Metric.tendsto_nhds.mp hx ε hε] with i hi hi'
  rw [(h _ hnM).2 (u i) (hK i hi n hk) a ha', ha]
  exact hi'

private lemma realize {u v : E} {r} (h : Journey D.p D.L u v r) :
    ∀ (a b : D.Leaf o), a.pt = u → b.pt = v → ∃ γ : Path a b,
      eVariationOn (γ : I → D.Leaf o) univ ≤ ENNReal.ofReal r := by
  induction h with
  | stay u =>
    intro a b ha hb
    obtain rfl := ext (ha.trans hb.symm)
    refine ⟨Path.refl a, le_of_eq ?_⟩
    rw [ENNReal.ofReal_zero]
    exact (eVariationOn.eq_zero_iff _).mpr (fun _ _ _ _ => edist_self _)
  | @move u v h =>
    rintro a b rfl rfl
    obtain ⟨f, h0, h1, he⟩ := D.segment h
    let g : I → D.Leaf o := fun t => ⟨f t, advance a (by rw [← h0]; exact (he 0 t).1)⟩
    have hg (s t) : dist (g s) (g t) ≤ dist (proj a) (proj b) * dist s t :=
      ((near_of_move (a := g s) (b := g t) (he s t).1).trans (he s t).2).le
    have hl : LipschitzWith (nndist (proj a) (proj b)) g := LipschitzWith.of_dist_le_mul hg
    exact ⟨⟨⟨g, hl.continuous⟩, ext h0, ext h1⟩, speed_length dist_nonneg hg⟩
  | @join u w v r s h k ih ik =>
    rintro a b rfl rfl
    obtain ⟨l, hl⟩ := a.access
    let c : D.Leaf o := ⟨w, _, hl.join h⟩
    obtain ⟨f, hf⟩ := ih a c rfl rfl
    obtain ⟨g, hg⟩ := ik c b rfl rfl
    rw [ENNReal.ofReal_add (dist_nonneg.trans (D.cost h).1) (dist_nonneg.trans (D.cost k).1)]
    exact ⟨f.trans g, (trans_length f g).trans (add_le_add hf hg)⟩

private lemma length : IsLengthSpace (D.Leaf o) := by
  intro a b ε hε
  obtain ⟨r, h, hr⟩ := get_path (a := a) (b := b) (lt_add_of_pos_right (dist a b) hε)
  obtain ⟨f, hf⟩ := realize h a b rfl rfl
  exact ⟨f, hf.trans (ENNReal.ofReal_le_ofReal hr.le)⟩

private def MovesFiber (D : Marks X E) (o : E) (x : X) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ a b s t, Journey D.p D.L o a s ∧ Journey D.p D.L a b t ∧
    t < r ∧ D.p a = x ∧ D.p b = x ∧ a ≠ b

private lemma failure {x : X} (h : D.MovesFiber o x) :
    ¬ IsCoveringMap (proj : D.Leaf o → X) := by
  intro cov
  obtain ⟨hd, V, hx, hV, _, e, he⟩ := cov x
  let _ := hd
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨a, b, s, t, ha, hab, ht, hax, hbx, hne⟩ := h r hr
  let A : D.Leaf o := ⟨a, s, ha⟩
  let B : D.Leaf o := ⟨b, _, ha.join hab⟩
  obtain ⟨f, hf⟩ := realize hab A B rfl rfl
  have hv (i : I) : f i ∈ proj ⁻¹' V := by
    apply hsub
    rw [mem_ball, ← show proj A = x from hax]
    apply (down _ _).trans_lt
    have hh := (eVariationOn.edist_le (f : I → D.Leaf o) (mem_univ i) (mem_univ 0)).trans hf
    rw [f.source, edist_dist] at hh
    exact ((ENNReal.ofReal_le_ofReal_iff (dist_nonneg.trans (D.cost hab).1)).mp hh).trans_lt ht
  let g : I → (proj ⁻¹' V : Set (D.Leaf o)) := fun i => ⟨f i, hv i⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (e.continuous.comp hg).snd (x := 0) (y := 1)
  have heq : g 0 = g 1 := by
    apply e.injective
    refine Prod.ext (Subtype.ext ?_) hc
    rw [he, he]
    change proj (f 0) = proj (f 1)
    rw [f.source, f.target]
    exact hax.trans hbx.symm
  have heq' : f 0 = f 1 := congrArg Subtype.val heq
  rw [f.source, f.target] at heq'
  exact hne (congrArg Leaf.pt heq')

end Marks


private def UniqueSegments (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Path x y, IsGeodesic γ ∧ ∀ δ : Path x y, IsGeodesic δ → δ = γ

private lemma sufficient {X E : Type} [MetricSpace X] [CompleteSpace X]
    (hg : UniqueSegments X) (hb : ∃ R : ℝ, 0 < R ∧ ∀ x y : X, dist x y < R)
    (hc : LocallyContractibleSpace X) (D : Marks X E) {o : E} {x : X}
    (hm : D.MovesFiber o x) : type_of% @OMA.S_mo_429553.main := by
  have : PathConnectedSpace X :=
    ⟨⟨x⟩, fun a b => ⟨(hg a b).choose⟩⟩
  refine ⟨X, D.Leaf o, inferInstance, inferInstance, Marks.proj, ?_, Marks.length,
    inferInstance, hc, ?_, Marks.complete, Marks.local_homeo,
    fun _ _ f => variation_projection _ Marks.local_isometry f.continuous, Marks.failure hm⟩
  · intro a b ε hε
    obtain ⟨f, hf, _⟩ := hg a b
    exact ⟨f, (speed_length dist_nonneg (fun i j => (hf i j).le)).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))⟩
  · obtain ⟨R, hr, hR⟩ := hb
    intro a
    refine ⟨R, hr, fun b _ c _ => ?_⟩
    obtain ⟨f, hf, hu⟩ := hg b c
    exact ⟨f, hf, fun _ => hR _ _, hu⟩


/-- Local transport of a real mark. The radius may deteriorate with the
upper bound on the mark. No continuity in the mark is needed. -/
private def Law {B : Type} [MetricSpace B] (T : B → B → ℝ → ℝ) (M r : ℝ) : Prop :=
  ∀ x y z : B, ∀ u : ℝ, u ≤ M → dist x y < r → dist y z < r → dist x z < r →
    T x x u = u ∧ T x y u ≤ u + dist x y ∧ T y z (T x y u) = T x z u

private structure Transport (B : Type) [MetricSpace B] where
  T : B → B → ℝ → ℝ
  small : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧ Law T M r

namespace Transport
variable {B : Type} [MetricSpace B] (P : Transport B)

private def link (a b : B × ℝ) : Prop :=
  ∃ M r : ℝ, 0 < r ∧ Law P.T M r ∧ dist a.1 b.1 < r ∧
    a.2 + dist a.1 b.1 ≤ M ∧ b.2 + dist a.1 b.1 ≤ M ∧ P.T a.1 b.1 a.2 = b.2

private lemma step {a b : B × ℝ} (h : P.link a b) :
    P.T a.1 b.1 a.2 = b.2 ∧ b.2 ≤ a.2 + dist a.1 b.1 ∧ P.link b a := by
  obtain ⟨M, r, hr, hl, hd, ha, hb, he⟩ := h
  obtain ⟨e₁, h', e₂⟩ := hl a.1 b.1 a.1 a.2
    (by linarith [dist_nonneg (x := a.1) (y := b.1)]) hd (by rwa [dist_comm])
    (by rwa [dist_self])
  rw [he, e₁] at e₂
  exact ⟨he, he ▸ h', M, r, hr, hl, by rw [dist_comm]; exact ⟨hd, hb, ha, e₂⟩⟩

private lemma short {M r : ℝ} (hr : 0 < r) (hl : Law P.T M r)
    (a : B × ℝ) (y : B) (hd : dist a.1 y < r) (ha : a.2 + 2*dist a.1 y ≤ M) :
    P.link a (y, P.T a.1 y a.2) := by
  have hn := dist_nonneg (x := a.1) (y := y)
  have h := (hl a.1 y y a.2 (by linarith) hd (by simpa using hr) hd).2.1
  exact ⟨M,r,hr,hl,hd, by linarith, by dsimp; linarith, rfl⟩

private lemma part {a b : B × ℝ} (h : P.link a b) {x y : B}
    (hxy : dist a.1 x + dist x y + dist y b.1 = dist a.1 b.1) :
    P.link (x, P.T a.1 x a.2) (y, P.T a.1 y a.2) := by
  obtain ⟨M,r,hr,hl,hd,ha,hb,he⟩ := h
  have n₁ := dist_nonneg (x := a.1) (y := x)
  have n₂ := dist_nonneg (x := x) (y := y)
  have n₃ := dist_nonneg (x := y) (y := b.1)
  have ha' : a.2 ≤ M := by linarith
  have hb' : b.2 ≤ M := by linarith
  have hay := dist_triangle a.1 x y
  have hby := dist_comm b.1 y
  obtain ⟨_, hax, e⟩ := hl a.1 x y a.2 ha' (by linarith) (by linarith) (by linarith)
  have he' := (hl a.1 b.1 y a.2 ha' hd (by linarith) (by linarith)).2.2
  rw [he] at he'
  have h₁ := (hl b.1 y y b.2 hb' (by linarith) (by simpa using hr) (by linarith)).2.1
  exact ⟨M,r,hr,hl,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,e⟩

private lemma self (x : B) (a : ℝ) : P.T x x a = a := by
  obtain ⟨r,hr,h⟩ := P.small a
  have hs : dist x x < r := by simpa using hr
  exact (h x x x a le_rfl hs hs hs).1

private lemma segment (hg : UniqueSegments B) {a b : B × ℝ} (h : P.link a b) :
    ∃ f : I → B × ℝ, f 0 = a ∧ f 1 = b ∧ ∀ i j,
      P.link (f i) (f j) ∧ dist (f i).1 (f j).1 = dist a.1 b.1 * dist i j := by
  obtain ⟨g, hg, _⟩ := hg a.1 b.1
  let f : I → B × ℝ := fun i => (g i, P.T a.1 (g i) a.2)
  have hsub (i j : I) (hij : i ≤ j) : P.link (f i) (f j) := by
    apply P.part h
    have hs := hg i 0
    rw [g.source, dist_comm (g i)] at hs
    have ht := hg 1 j
    rw [g.target, dist_comm b.1] at ht
    rw [hs, hg i j, ht, ← mul_add, ← mul_add]
    simp only [Subtype.dist_eq, Real.dist_eq, show (↑(0 : I) : ℝ) = 0 from rfl,
      show (↑(1 : I) : ℝ) = 1 from rfl,
      sub_zero, abs_of_nonneg i.property.1, abs_of_nonpos (sub_nonpos.mpr (show i.val ≤ j.val from hij)),
      abs_of_nonneg (sub_nonneg.mpr j.property.2)]
    ring
  refine ⟨f, by simp [f, P.self], by simp [f, (P.step h).1], fun i j => ⟨?_,hg i j⟩⟩
  exact (le_total i j).elim (hsub i j) (fun h => (P.step (hsub j i h)).2.2)


private lemma sum_cost {a b : B × ℝ} {t} (h : Journey Prod.fst P.link a b t) :
    dist a.1 b.1 ≤ t ∧ b.2 ≤ a.2 + t := by
  induction h with
  | stay => simp
  | move l => exact ⟨le_rfl, (P.step l).2.1⟩
  | join _ _ i j =>
    exact ⟨(dist_triangle _ _ _).trans (add_le_add i.1 j.1), by linarith [i.2, j.2]⟩

private lemma close {M r} (hl : Law P.T M r) {a b : B × ℝ} {t}
    (h : Journey Prod.fst P.link a b t) (ht : t < r) (ha : a.2 + t ≤ M) :
    P.T a.1 b.1 a.2 = b.2 := by
  induction h with
  | stay a => exact P.self _ _
  | move h => exact (P.step h).1
  | @join a b c s t h k ih ik =>
    obtain ⟨hs,hb⟩ := P.sum_cost h
    have ht' := (P.sum_cost k).1
    have ns := dist_nonneg.trans hs
    have nt := dist_nonneg.trans ht'
    have e := (hl a.1 b.1 c.1 a.2 (by linarith) (by linarith) (by linarith)
      (by linarith [dist_triangle a.1 b.1 c.1])).2.2
    rw [← e, ih (by linarith) (by linarith)]
    exact ik (by linarith) (by linarith)

private def data (hg : UniqueSegments B) : Marks B (B × ℝ) where
  p := Prod.fst
  L := P.link
  rev h := (P.step h).2.2
  segment := P.segment hg
  height := Prod.snd
  rise h := (P.step h).2.1
  charts M := by
    obtain ⟨r,hr,hl⟩ := P.small (M+2)
    refine ⟨min r 1, lt_min hr one_pos, fun a ha => ⟨?_, ?_⟩⟩
    · intro x hx
      rw [dist_comm] at hx
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
      exact ⟨_, rfl, P.short hr hl a x h₁ (by linarith)⟩
    intro b t h ht he
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
    have e := P.close hl h h₁ (by linarith)
    rw [he, P.self] at e
    exact Prod.ext he e.symm

variable {X : Type} [MetricSpace X]

private def pull (q : X → B) (hq : ∀ x y, dist (q x) (q y) ≤ dist x y) : Transport X where
  T x y := P.T (q x) (q y)
  small M := by
    obtain ⟨r,hr,h⟩ := P.small M
    refine ⟨r,hr,fun x y z u hu hx hy hz => ?_⟩
    obtain ⟨e,k,f⟩ := h (q x) (q y) (q z) u hu ((hq x y).trans_lt hx)
      ((hq y z).trans_lt hy) ((hq x z).trans_lt hz)
    exact ⟨e,k.trans (by gcongr; exact hq x y),f⟩

/-- One marked curve. The base curve has bounded speed and the mark is
transported correctly on sufficiently short pieces. -/
private def Arc (x : B) (u v K : ℝ) : Prop :=
  ∃ (f : I → B) (a : I → ℝ) (M : ℝ) (δ : ℝ), 0 < δ ∧ 0 ≤ K ∧
    f 0 = x ∧ f 1 = x ∧ a 0 = u ∧ a 1 = v ∧ (∀ i, a i ≤ M) ∧
    (∀ i j, dist (f i) (f j) ≤ K * dist i j) ∧
    ∀ i j, dist i j < δ → P.T (f i) (f j) (a i) = a j

private lemma arc_cost {x : B} {u v K : ℝ} (h : P.Arc x u v K) :
    ∃ t, Journey Prod.fst P.link (x,u) (x,v) t ∧ t ≤ K := by
  obtain ⟨f,a,M,δ,hδ,hK,hf,hf',ha,ha',hb,hl,ht⟩ := h
  obtain ⟨r,hr,law⟩ := P.small (M+1)
  let g := fun i => (f i, a i)
  let d := min (min r 1 / (K+1)) δ
  have hd : 0 < d := by unfold d; positivity
  have edge (i j : I) (hij : dist i j < d) : P.link (g i) (g j) := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hij
    have h₃ := (lt_div_iff₀ (by positivity : 0 < K+1)).mp h₁
    obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
    have hn := dist_nonneg (x := i) (y := j)
    refine ⟨M+1,r,hr,law,?_,?_,?_,ht i j h₂⟩ <;>
      dsimp [g] <;> linarith [hl i j, hb i, hb j]
  obtain ⟨s, hs, hm, ⟨n, hn⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i : I => (show IsOpen (ball i (d/2)) from isOpen_ball))
    (fun i _ => mem_iUnion.mpr ⟨i, mem_ball_self (by positivity)⟩)
  have chain (k : ℕ) : ∃ t, Journey Prod.fst P.link (g 0) (g (s k)) t ∧ t ≤ K * (s k).val := by
    induction k with
    | zero => rw [hs]; exact ⟨0, .stay _, by simp⟩
    | succ k ih =>
      obtain ⟨t,hj,hk⟩ := ih
      obtain ⟨i,hi⟩ := hc k
      have hm' := hm (Nat.le_succ k)
      have hdist : dist (s k) (s (k+1)) < d := by
        linarith [dist_triangle_right (s k) (s (k+1)) i,
          mem_ball.mp (hi (left_mem_Icc.mpr hm')), mem_ball.mp (hi (right_mem_Icc.mpr hm'))]
      refine ⟨_, hj.join (.move (edge _ _ hdist)), ?_⟩
      have hu := hl (s k) (s (k+1))
      rw [dist_comm (s k), Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (s k).val ≤ (s (k+1)).val from hm'))] at hu
      dsimp [g]
      linarith
  have h := chain n
  rw [hn n le_rfl, show g 0 = (x,u) from Prod.ext hf ha,
    show g 1 = (x,v) from Prod.ext hf' ha'] at h
  simpa using h


private lemma push_arc {x : B} {u v K : ℝ} (h : P.Arc x u v K)
    {q : X → B} (hq : ∀ x y, dist (q x) (q y) ≤ dist x y)
    {j : B → X} (hj : ∀ b, q (j b) = b) (hl : ∀ a b, dist (j a) (j b) ≤ 2 * dist a b) :
    (P.pull q hq).Arc (j x) u v (2*K) := by
  obtain ⟨f,a,M,δ,hδ,hK,hf,hf',ha,ha',hb,hl',ht⟩ := h
  refine ⟨j ∘ f,a,M,δ,hδ,by positivity,congrArg j hf,congrArg j hf',ha,ha',hb,
    fun s t => (hl _ _).trans ?_,fun s t hst => ?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl' _ _) (by norm_num)
  · change P.T (q (j (f s))) (q (j (f t))) (a s) = a t
    rw [hj, hj]
    exact ht s t hst

private def Loops (P : Transport B) : Prop :=
  ∃ (x : B) (u : ℕ → ℝ) (K : ℕ → ℝ),
    (∀ n, P.Arc x (u n) (u (n+1)) (K n)) ∧
    (∀ n, u n ≠ u (n+1)) ∧ ∀ ε : ℝ, 0 < ε → ∃ n, K n < ε

private lemma loops_pull (h : P.Loops) {q : X → B}
    (hq : ∀ x y, dist (q x) (q y) ≤ dist x y)
    {j : B → X} (hj : ∀ b, q (j b) = b) (hl : ∀ a b, dist (j a) (j b) ≤ 2 * dist a b) :
    (P.pull q hq).Loops := by
  obtain ⟨x,u,K,h,hu,hK⟩ := h
  refine ⟨j x,u,fun n => 2*K n,fun n => P.push_arc (h n) hq hj hl,hu,fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := hK (ε/2) (by positivity)
  exact ⟨n, by linarith⟩

private lemma loops_suffice [CompleteSpace B] (hg : UniqueSegments B)
    (hb : ∃ R : ℝ, 0 < R ∧ ∀ x y : B, dist x y < R)
    (hc : LocallyContractibleSpace B) (h : P.Loops) :
    type_of% @OMA.S_mo_429553.main := by
  obtain ⟨x,u,K,h,hu,hK⟩ := h
  have access (n : ℕ) : ∃ t, Journey Prod.fst P.link (x,u 0) (x,u n) t := by
    induction n with
    | zero => exact ⟨_,.stay _⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨s,hs,_⟩ := P.arc_cost (h n)
      exact ⟨_, ht.join hs⟩
  apply sufficient hg hb hc (P.data hg) (o := (x,u 0)) (x := x)
  intro ε hε
  obtain ⟨n,hn⟩ := hK ε hε
  obtain ⟨s,hs⟩ := access n
  obtain ⟨t,ht,ht'⟩ := P.arc_cost (h n)
  exact ⟨(x,u n),(x,u (n+1)),s,t,hs,ht,ht'.trans_lt hn,rfl,rfl,
    fun he => hu n (congrArg Prod.snd he)⟩

end Transport


/-! The compact space of tilings. A raw parameter 1 splits into two
zeros in normal form. Tile indices start at 0. -/
namespace Tiling

private abbrev Raw := ℕ → I
private def prepend (v : I) (x : Raw) : Raw
  | 0 => v
  | i+1 => x i
private def drop (x : Raw) : Raw := fun i => x (i+1)

private def expand (x : Raw) : ℕ → I
  | 0 => if x 0 = 1 then 0 else x 0
  | i+1 => expand (if x 0 = 1 then prepend 0 (drop x) else drop x) i

private lemma first (v : I) (x : Raw) (hv : v ≠ 1) :
    expand (prepend v x) = prepend v (expand x) := by
  funext n
  cases n <;> rw [expand, if_neg (show prepend v x 0 ≠ 1 from hv)] <;> rfl

private lemma split_one (x : Raw) :
    expand (prepend 1 x) = prepend 0 (prepend 0 (expand x)) := by
  funext n
  cases n with
  | zero => simp [expand, prepend]
  | succ i =>
    rw [expand, if_pos (show prepend 1 x 0 = 1 from rfl), first 0 _ zero_ne_one]
    rfl

private lemma unpack (x : Raw) : prepend (x 0) (drop x) = x := by
  funext i; cases i <;> rfl

private lemma normalized (x : Raw) (i : ℕ) : expand x i ≠ 1 := by
  induction i generalizing x with
  | zero => rw [expand]; split <;> simp_all
  | succ i ih => rw [expand]; exact ih _

private lemma fixed {x : Raw} (h : ∀ i, x i ≠ 1) : expand x = x := by
  funext i
  induction i generalizing x with
  | zero => rw [expand, if_neg (h 0)]
  | succ i ih =>
    rw [expand, if_neg (h 0)]
    exact ih (x := drop x) fun j => h _

private structure Base where
  raw : Raw
  norm : ∀ i, raw i ≠ 1

private def q (x : Raw) : Base := ⟨expand x, normalized x⟩

private lemma base_ext {x y : Base} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; congr

private lemma canonical (x : Base) : q x.raw = x := base_ext (fixed x.norm)

private def pos (x : Raw) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 + (x i).val)

private lemma pos_zero (x : Raw) : pos x 0 = 0 := by simp [pos]

private lemma pos_succ (x : Raw) (n : ℕ) :
    pos x (n+1) = pos x n + (1 + (x n).val) := Finset.sum_range_succ _ _

private lemma shift_pos (v : I) (x : Raw) (n : ℕ) :
    pos (prepend v x) (n+1) = (1 + v.val) + pos x n := by
  unfold pos
  rw [Finset.sum_range_succ', add_comm]
  rfl

private lemma pos_bounds (x : Raw) (n : ℕ) :
    (n : ℝ) ≤ pos x n ∧ pos x n ≤ 2*n := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih =>
    rw [pos_succ, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2, (x n).property.1, (x n).property.2]

private lemma pos_mono (x : Raw) : StrictMono (pos x) := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [pos_succ]; linarith [(x n).property.1]

private def Visible (x : Raw) (s v : ℝ) : Prop :=
  ∃ i, pos x i = s ∧ (x i).val = v ∧ 0 < v ∧ v < 1

private lemma vis_prepend (u : I) (x : Raw) (s v : ℝ) :
    Visible (prepend u x) s v ↔
      (s = 0 ∧ u.val = v ∧ 0 < v ∧ v < 1) ∨ Visible x (s - (1 + u.val)) v := by
  constructor
  · rintro ⟨i, hi, he⟩
    cases i with
    | zero => exact Or.inl ⟨hi.symm.trans (pos_zero _), he⟩
    | succ i =>
      rw [shift_pos] at hi
      exact Or.inr ⟨i, by linarith, he⟩
  · rintro (⟨rfl,h⟩|⟨i,hi,he⟩)
    · exact ⟨0,pos_zero _,h⟩
    · exact ⟨i+1,by rw [shift_pos]; linarith,he⟩

private lemma vis_expand (x : Raw) (s v : ℝ) :
    Visible (expand x) s v ↔ Visible x s v := by
  suffices ∀ n : ℕ, ∀ x : Raw, ∀ s : ℝ, s < n →
      (Visible (expand x) s v ↔ Visible x s v) by
    obtain ⟨n,hn⟩ := exists_nat_gt s
    exact this n x s hn
  intro n
  induction n with
  | zero =>
    intro x s hs
    rw [Nat.cast_zero] at hs
    have h (y : Raw) : ¬ Visible y s v := by
      rintro ⟨i,hi,_⟩
      linarith [(pos_bounds y i).1, Nat.cast_nonneg (α := ℝ) i]
    simp [h]
  | succ n ih =>
    intro x s hs
    rw [Nat.cast_succ] at hs
    conv => lhs; arg 1; arg 1; rw [← unpack x]
    conv => rhs; arg 1; rw [← unpack x]
    by_cases h : x 0 = 1
    · rw [h,split_one,vis_prepend,vis_prepend,vis_prepend]
      simp only [show (0 : I).val = 0 from rfl, show (1 : I).val = 1 from rfl,
        show s - (1+0) - (1+0) = s - (1+1) by ring,
        ih (drop x) (s-(1+1)) (by linarith)]
      grind
    · rw [first _ _ h,vis_prepend,vis_prepend,ih _ _ (by linarith [(x 0).property.1])]


private def w (n : ℕ) : ℝ := (n+1 : ℝ) * (1 + Real.log (n+1))

private lemma w_one (n : ℕ) : 1 ≤ w n := by
  have h : 1 ≤ (n:ℝ)+1 := by simp
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_right (Real.log_nonneg h))

private lemma w_pos (n : ℕ) : 0 < w n := lt_of_lt_of_le one_pos (w_one _)

private lemma w_mono : Monotone w := by
  intro i j h
  have h' : (i : ℝ)+1 ≤ j+1 := by exact_mod_cast Nat.succ_le_succ h
  exact mul_le_mul h' (add_le_add le_rfl (Real.log_le_log (by positivity) h'))
    (by linarith [Real.log_nonneg (show 1 ≤ (i : ℝ)+1 by simp)]) (by positivity)

private def Step (x y : Raw) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i, |pos x (i+1) - pos y (i+1)| ≤ r * w i

private inductive Chain : Base → Base → ℝ → Prop
  | move {x y r} : Step x y r → Chain (q x) (q y) r
  | join {a b c r s} : Chain a b r → Chain b c s → Chain a c (r+s)

private lemma chain_nonneg {x y : Base} {r} (h : Chain x y r) : 0 ≤ r := by
  induction h with
  | move h => exact h.1
  | join _ _ i j => exact add_nonneg i j

private lemma chain_rev {x y : Base} {r} (h : Chain x y r) : Chain y x r := by
  induction h with
  | move h => exact .move ⟨h.1,fun i => (abs_sub_comm ..).trans_le (h.2 i)⟩
  | join _ _ i j => rw [add_comm]; exact j.join i

private lemma Step.bound {x y r} (h : Step x y r) (n : ℕ) :
    |pos x n - pos y n| ≤ r * w n := by
  cases n with
  | zero => simp only [pos_zero,sub_self,abs_zero]; exact mul_nonneg h.1 (w_pos _).le
  | succ n => exact (h.2 n).trans (mul_le_mul_of_nonneg_left (w_mono (Nat.le_succ _)) h.1)

private lemma Step.param {x y r} (h : Step x y r) (n : ℕ) :
    |(x n).val - (y n).val| ≤ r * (2*w n) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.bound n)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.2 n)
  rw [pos_succ,pos_succ] at h₃ h₄
  rw [abs_le]; constructor <;> linarith

private lemma track {a b : Base} {r s v : ℝ} {n : ℕ} (h : Chain a b r)
    (ha : Visible a.raw s v) (hs : s + r * (2*w n) < n)
    (hv : r * (2*w n) < v) (hv' : v + r * (2*w n) < 1) :
    ∃ t u, Visible b.raw t u ∧ |t-s| ≤ r*(2*w n) ∧ |u-v| ≤ r*(2*w n) := by
  induction h generalizing s v with
  | @move x y r h =>
    obtain ⟨i,rfl,rfl,h₁,h₂⟩ := (vis_expand x s v).mp ha
    have hn := w_pos n
    have hin : i ≤ n := by
      have : (i : ℝ) < n := by nlinarith [h.1, (pos_bounds x i).1]
      exact le_of_lt (by exact_mod_cast this)
    have e := (h.param i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w_mono hin) (by norm_num)) h.1)
    obtain ⟨e₁,e₂⟩ := abs_le.mp e
    refine ⟨pos y i,(y i).val,(vis_expand _ _ _).mpr
      ⟨i,rfl,rfl,by linarith,by linarith⟩,?_,(abs_sub_comm ..).trans_le e⟩
    rw [abs_sub_comm]
    exact (h.bound i).trans (mul_le_mul_of_nonneg_left (by linarith [w_mono hin]) h.1)
  | @join a b c r t h k ih ik =>
    have ht := mul_nonneg (chain_nonneg k) (show 0 ≤ 2*w n by linarith [w_pos n])
    obtain ⟨u,z,hz,hu,hz'⟩ := ih ha (by linarith) (by linarith) (by linarith)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    obtain ⟨h₃,h₄⟩ := abs_le.mp hz'
    obtain ⟨u',z',h',h₅,h₆⟩ := ik hz (by linarith) (by linarith) (by linarith)
    refine ⟨u',z',h',?_,?_⟩
    · linarith [abs_sub_le u' u s]
    · linarith [abs_sub_le z' z v]


private lemma max_step (x y : Raw) : Step x y 1 := by
  refine ⟨zero_le_one, fun i => ?_⟩
  have h : (i:ℝ)+1 ≤ w i :=
    le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.log_nonneg (by simp)))
  have h₁ := pos_bounds x (i+1)
  have h₂ := pos_bounds y (i+1)
  rw [Nat.cast_succ] at h₁ h₂
  rw [abs_le]; constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

private lemma chain_zero (x : Base) : Chain x x 0 := by
  have h : Step x.raw x.raw 0 := ⟨le_rfl,by simp⟩
  simpa only [canonical] using Chain.move h

private def costs (x y : Base) := {r | Chain x y r}
private lemma costs_ne (x y : Base) : (costs x y).Nonempty :=
  ⟨1,by change Chain x y 1; simpa only [canonical] using Chain.move (max_step x.raw y.raw)⟩
private lemma costs_bdd (x y : Base) : BddBelow (costs x y) :=
  ⟨0, fun _ h => chain_nonneg h⟩
private lemma low {x y : Base} {r} (h : Chain x y r) : sInf (costs x y) ≤ r :=
  csInf_le (costs_bdd x y) h
private lemma symmetry (a b : Base) : sInf (costs a b) = sInf (costs b a) :=
  congrArg sInf (Set.ext fun _ => ⟨chain_rev,chain_rev⟩)

private lemma pos_gap (x : Raw) {i j : ℕ} (h : i ≠ j) : 1 ≤ |pos x i - pos x j| := by
  rcases lt_or_gt_of_ne h with h|h
  · have hh := (pos_mono x).monotone (show i+1 ≤ j from h)
    rw [pos_succ] at hh
    linarith [(x i).property.1, neg_le_abs (pos x i - pos x j)]
  · have hh := (pos_mono x).monotone (show j+1 ≤ i from h)
    rw [pos_succ] at hh
    linarith [(x j).property.1, le_abs_self (pos x i - pos x j)]

private lemma value_equal {x y : Base} (h : sInf (costs x y) = 0)
    {i : ℕ} (hp : pos x.raw i = pos y.raw i) (hv : 0 < (x.raw i).val) :
    x.raw i = y.raw i := by
  have hv' : (x.raw i).val < 1 :=
    lt_of_le_of_ne (x.raw i).property.2 (fun e => x.norm i (Subtype.ext e))
  apply Subtype.ext
  by_contra hne
  let v := (x.raw i).val
  let s := pos x.raw i
  obtain ⟨n,hn⟩ := exists_nat_gt s
  let ε := min (min ((n:ℝ)-s) v) (min (1-v) |(y.raw i).val - v|)
  have he : 0 < ε := lt_min (lt_min (sub_pos.mpr hn) hv)
    (lt_min (sub_pos.mpr hv') (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))
  have hw : 0 < 2*w n := by linarith [w_pos n]
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt (costs_ne x y)
    (h.trans_lt (div_pos he hw))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ((lt_div_iff₀ hw).mp hr')
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₂
  obtain ⟨t,u,⟨j,hj,hu,_⟩,ht,hu'⟩ := track (n := n) (s := s) (v := v) hr
    ⟨i,rfl,rfl,hv,hv'⟩ (by linarith) h₄ (by linarith)
  have eji : j = i := by
    by_contra hji
    have hh := pos_gap y.raw hji
    rw [hj, ← hp] at hh
    change 1 ≤ |t - s| at hh
    linarith [show 0 < v from hv]
  rw [eji] at hu
  rw [hu] at h₆
  exact not_lt_of_ge hu' h₆

private instance baseMetric : MetricSpace Base where
  dist x y := sInf (costs x y)
  dist_self x := le_antisymm (low (chain_zero x))
    (le_csInf (costs_ne x x) (fun _ h => chain_nonneg h))
  dist_comm := symmetry
  dist_triangle a b c := by
    rw [← sub_le_iff_le_add]
    apply le_csInf (costs_ne a b)
    intro r hr
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    apply le_csInf (costs_ne b c)
    intro s hs
    rw [sub_le_iff_le_add, add_comm]
    exact low (Chain.join hr hs)
  eq_of_dist_eq_zero := by
    intro a b h
    have h' : sInf (costs b a) = 0 := (symmetry _ _).trans h
    have he (i) (hp : pos a.raw i = pos b.raw i) : a.raw i = b.raw i := by
      rcases (a.raw i).property.1.eq_or_lt with h₁|h₁
      · rcases (b.raw i).property.1.eq_or_lt with h₂|h₂
        · exact Subtype.ext (h₁.symm.trans h₂)
        · exact (value_equal h' hp.symm h₂).symm
      · exact value_equal h hp h₁
    apply base_ext
    funext i
    apply he
    induction i with
    | zero => rw [pos_zero,pos_zero]
    | succ i ih => rw [pos_succ,pos_succ,ih,he i ih]

private lemma approx {a b : Base} {r : ℝ} (h : dist a b < r) :
    ∃ t, Chain a b t ∧ t < r := exists_lt_of_csInf_lt (costs_ne a b) h

private lemma step_le {x y r} (h : Step x y r) : dist (q x) (q y) ≤ r := low (.move h)


private lemma tail_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x y : Raw, ∀ i ≥ N, |pos x (i+1) - pos y (i+1)| ≤ ε*w i := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (1/ε))
  refine ⟨N, fun x y i hi => ?_⟩
  have hi' : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hlog := Real.log_le_log (Real.exp_pos (1/ε)) (by linarith : Real.exp (1/ε) ≤ i+1)
  rw [Real.log_exp] at hlog
  have he := (div_le_iff₀ hε).mp hlog
  have hbound := mul_le_mul_of_nonneg_left
    (show 1 ≤ ε*(1+Real.log (i+1)) by linarith) (show 0 ≤ (i:ℝ)+1 by positivity)
  have hx := pos_bounds x (i+1)
  have hy := pos_bounds y (i+1)
  rw [Nat.cast_succ] at hx hy
  unfold w
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private lemma cont_q : Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := tail_bound he
  have h (i : ℕ) : ∀ᶠ y in 𝓝 x, |pos y (i+1) - pos x (i+1)| < ε/2 * w i := by
    have hc : Continuous (fun y : Raw => |pos y (i+1) - pos x (i+1)|) := by
      unfold pos; fun_prop
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simpa using mul_pos he (w_pos i)
  filter_upwards [(eventually_all_finite (Set.finite_Iio N)).mpr (fun i _ => h i)] with y hy
  refine (step_le (x := y) (y := x) ⟨he.le,fun i => ?_⟩).trans_lt (half_lt_self hε)
  rcases lt_or_ge i N with hi|hi
  · exact (hy i hi).le
  exact hN y x i hi

private lemma onto : Function.Surjective q := fun x => ⟨_, canonical x⟩
private instance compact : CompactSpace Base := ⟨by
  rw [← Set.range_eq_univ.mpr onto]
  exact isCompact_range cont_q⟩

private def blend (t x y : I) : I :=
  ⟨(1-t.val)*x.val + t.val*y.val,
   by have := sub_nonneg.mpr t.property.2; exact add_nonneg
        (mul_nonneg this x.property.1) (mul_nonneg t.property.1 y.property.1),
   by nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr x.property.2),
       mul_nonneg t.property.1 (sub_nonneg.mpr y.property.2)]⟩

private lemma mix_pos (t : I) (x y : Raw) (n : ℕ) :
    pos (fun i => blend t (x i) (y i)) n = (1-t.val)*pos x n + t.val*pos y n := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih => rw [pos_succ, ih, pos_succ, pos_succ]; dsimp [blend]; ring

private lemma cut {x y : Base} {r : ℝ} (h : Chain x y r) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ r) :
    ∃ z, dist x z ≤ s ∧ dist z y ≤ r-s := by
  induction h generalizing s with
  | @move x y r h =>
    rcases h.1.eq_or_lt with e|hr
    · exact ⟨_, (dist_self _).trans_le hs, (step_le h).trans (by linarith)⟩
    let t : I := ⟨s/r, div_nonneg hs hr.le, (div_le_one hr).mpr ht⟩
    have he : t.val*r = s := div_mul_cancel₀ s hr.ne'
    refine ⟨q (fun i => blend t (x i) (y i)),
      step_le ⟨hs,fun i => ?_⟩,step_le ⟨sub_nonneg.mpr ht,fun i => ?_⟩⟩
    · rw [mix_pos, show ∀ u v : ℝ, u - ((1-t.val)*u + t.val*v) = t.val*(u-v) by intros; ring,
        abs_mul,abs_of_nonneg t.property.1]
      exact (mul_le_mul_of_nonneg_left (h.2 i) t.property.1).trans_eq (by rw [← mul_assoc,he])
    · rw [mix_pos, show ∀ u v : ℝ, (1-t.val)*u + t.val*v - v = (1-t.val)*(u-v) by intros; ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact (mul_le_mul_of_nonneg_left (h.2 i) (sub_nonneg.mpr t.property.2)).trans_eq
        (by rw [← mul_assoc,sub_mul,one_mul,he])
  | @join a b c r t h k ih ik =>
    rcases le_total s r with hsr|hrs
    · obtain ⟨z,hz,hz'⟩ := ih hs hsr
      have hbc : dist b c ≤ t := low k
      exact ⟨z,hz,by linarith [dist_triangle z b c]⟩
    obtain ⟨z,hz,hz'⟩ := ik (sub_nonneg.mpr hrs) (by linarith : s-r ≤ t)
    have hab : dist a b ≤ r := low h
    exact ⟨z,by linarith [dist_triangle a b z],by linarith⟩


private lemma between (a b : Base) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ dist a b) :
    ∃ z, dist a z = s ∧ dist z b = dist a b - s := by
  obtain ⟨z, hz, hmin⟩ := (isClosed_le ((continuous_const (y := a)).dist continuous_id)
    (continuous_const (y := s))).isCompact.exists_isMinOn
      ⟨a,by simp [hs]⟩ (continuous_id.dist (continuous_const (y := b))).continuousOn
  change dist a z ≤ s at hz
  have h : dist z b ≤ dist a b - s := by
    by_contra! hn
    obtain ⟨r,hr,hr'⟩ := approx (show dist a b < dist z b + s by linarith)
    have hc : dist a b ≤ r := low hr
    obtain ⟨w,hw,hw'⟩ := cut hr hs (ht.trans hc)
    have hzw : dist z b ≤ dist w b := hmin hw
    linarith
  exact ⟨z,by linarith [dist_triangle a z b],by linarith [dist_triangle a z b]⟩

private lemma straight (a b : Base) : ∃ f : Path a b, IsGeodesic f := by
  let K := dist a b
  let R : (I × Base) → (I × Base) → Prop := fun p q => dist p.2 q.2 = K * dist p.1 q.1
  have refl (p) : R p p := by simp [R]
  have symm (p q) (h : R p q) : R q p := by
    unfold R at *
    rwa [dist_comm q.2, dist_comm q.1]
  let S : Set (Set (I × Base)) := {s | ∀ p ∈ s, ∀ q ∈ s, R p q}
  have hc : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    intro c hc ht _
    refine ⟨⋃₀ c, ?_,fun s hs => subset_sUnion_of_mem hs⟩
    rintro p ⟨s,hs,hp⟩ q ⟨t,ht',hq⟩
    rcases ht.total hs ht' with h|h
    · exact hc ht' _ (h hp) _ hq
    · exact hc hs _ hp _ (h hq)
  have init : ({(0,a),(1,b)} : Set (I × Base)) ∈ S := by
    have hab : R (0,a) (1,b) := by simp [R,K,Subtype.dist_eq,Real.dist_eq]
    intro p hp q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | exact refl _ | exact hab | exact symm _ _ hab
  obtain ⟨C,hsub,hmax⟩ := zorn_subset_nonempty S hc _ init
  have hC : ∀ p ∈ C, ∀ q ∈ C, R p q := hmax.1
  have add (p) (h : ∀ q ∈ C, R p q) : p ∈ C := by
    have hin : insert p C ∈ S := by
      rintro x (rfl|hx) y (rfl|hy)
      · exact refl _
      · exact h y hy
      · exact symm _ _ (h x hx)
      · exact hC x hx y hy
    exact hmax.2 hin (subset_insert p C) (mem_insert p _)
  have hcl : IsClosed C := by
    apply isClosed_of_closure_subset
    intro p hp
    apply add
    intro q hq
    have hh : IsClosed {u | R u q} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun x hx => hC x hx q hq) hh hp
  have h0 : ((0:I),a) ∈ C := hsub (by simp)
  have h1 : ((1:I),b) ∈ C := hsub (by simp)
  have reach (t : I) : ∃ y, (t,y) ∈ C := by
    obtain ⟨⟨u,x⟩,⟨hx,hu⟩,h₁⟩ := (hcl.isCompact.inter_right
      (isClosed_le continuous_fst (continuous_const (y := t)))).exists_isMaxOn
      ⟨(0,a),h0,t.property.1⟩ continuous_fst.continuousOn
    obtain ⟨⟨v,y⟩,⟨hy,hv⟩,h₂⟩ := (hcl.isCompact.inter_right
      (isClosed_le (continuous_const (y := t)) continuous_fst)).exists_isMinOn
      ⟨(1,b),h1,t.property.2⟩ continuous_fst.continuousOn
    change u ≤ t at hu
    change t ≤ v at hv
    have d {i j : I} (h : i ≤ j) : dist i j = j.val - i.val := by
      rw [dist_comm,Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show i.val ≤ j.val from h))]
    have e (i j : I) (p q : Base) (hi : (i,p) ∈ C) (hj : (j,q) ∈ C) (h : i ≤ j) :
        dist p q = K * (j.val-i.val) := (hC _ hi _ hj).trans (by rw [d h])
    have ex := e u v x y hx hy (hu.trans hv)
    have hk : 0 ≤ K := dist_nonneg
    have hn := mul_nonneg hk (sub_nonneg.mpr (show t.val ≤ v.val from hv))
    obtain ⟨z,hz,hz'⟩ := between x y (K*(t.val-u.val))
      (mul_nonneg hk (sub_nonneg.mpr (show u.val ≤ t.val from hu))) (by linarith)
    refine ⟨z, add _ ?_⟩
    rintro ⟨w,p⟩ hp
    rcases le_total w t with h|h
    · have hwu : w ≤ u := h₁ (a := (w,p)) ⟨hp,h⟩
      apply symm
      change dist p z = K*dist w t
      rw [d h]
      linarith [e w u p x hp hx hwu, e w v p y hp hy (h.trans hv),
        dist_triangle p x z,dist_triangle p z y]
    · have hvw : v ≤ w := h₂ (a := (w,p)) ⟨hp,h⟩
      change dist z p = K*dist t w
      rw [d h]
      linarith [e u w x p hx hp (hu.trans h),e v w y p hy hp hvw,
        dist_triangle z y p,dist_triangle x z p]
  choose f hf using reach
  have hs (s t) : dist (f s) (f t) = dist a b * dist s t := hC _ (hf s) _ (hf t)
  have hl : LipschitzWith (nndist a b) f :=
    LipschitzWith.of_dist_le_mul fun s t => (hs s t).le
  have eq (t x) (h : (t,x) ∈ C) : f t = x := by
    have e : dist (f t) x = K*dist t t := hC _ (hf t) _ h
    simpa using e
  exact ⟨⟨⟨f,hl.continuous⟩,eq _ _ h0,eq _ _ h1⟩,hs⟩


private lemma blend_zero (x y : I) : blend 0 x y = x := by
  apply Subtype.ext; simp [blend]
private lemma blend_one (x y : I) : blend 1 x y = y := by
  apply Subtype.ext; simp [blend]
private lemma blend_same (t x : I) : blend t x x = x := by
  apply Subtype.ext; dsimp [blend]; ring

private lemma continuous_blend {Z : Type} [TopologicalSpace Z] {t x y : Z → I}
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => blend (t z) (x z) (y z)) := by
  unfold blend; fun_prop

private lemma flatten (S : Set I) (hf : S.Finite) :
    ∃ h : I → I, Continuous h ∧ ∀ a ∈ S, ∀ᶠ u in 𝓝 a, h u = a := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨id,continuous_id,by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨h,hc,hh⟩ := ih
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl a ha
    have h₃ : 0 < r/3 := by positivity
    let t : I → I := fun x => projIcc 0 1 zero_le_one ((dist x a - r/3)/(r/3))
    have ht : Continuous t := continuous_projIcc.comp (by fun_prop)
    refine ⟨fun x => blend (t x) a (h x), continuous_blend ht continuous_const hc, ?_⟩
    rintro b (hba|hbs)
    · subst b
      filter_upwards [ball_mem_nhds a h₃] with u hu
      have he : t u = 0 :=
        projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (mem_ball.mp hu).le) h₃.le)
      rw [he,blend_zero]
    · have hba : r ≤ dist b a := le_of_not_gt fun h => hb h hbs
      have hn : ∀ᶠ u in 𝓝 b, 2*(r/3) < dist u a :=
        (continuous_id.dist (continuous_const (y := a))).continuousAt.eventually
          (lt_mem_nhds (by change 2*(r/3) < dist b a; linarith))
      filter_upwards [hn, hh b hbs] with u hu he
      have he' : t u = 1 := projIcc_of_right_le _ ((one_le_div h₃).mpr (by linarith))
      rw [he',blend_one,he]

private lemma range_expand (x : Raw) (n : ℕ) :
    x n = 1 ∨ ∃ k ≤ 2*n, expand x k = x n := by
  induction n generalizing x with
  | zero =>
    by_cases h : x 0 = 1
    · exact Or.inl h
    · exact Or.inr ⟨0,le_rfl,by rw [expand, if_neg h]⟩
  | succ n ih =>
    rcases ih (drop x) with h|⟨k,hk,he⟩
    · exact Or.inl h
    right
    by_cases h : x 0 = 1
    · refine ⟨k+2, by omega, ?_⟩
      rw [expand,if_pos h,first _ _ zero_ne_one]
      exact he
    refine ⟨k+1,by omega,?_⟩
    rw [expand,if_neg h]
    exact he

private lemma expand_dep {N : ℕ} {x y : Raw} (h : ∀ i < N, x i = y i) :
    ∀ i < N, expand x i = expand y i := by
  intro i
  induction i generalizing x y N with
  | zero =>
    intro hi; rw [expand,expand,h _ hi]
  | succ i ih =>
    intro hi
    have he := h 0 (by omega)
    have ht : ∀ j < i+1, drop x j = drop y j := fun j hj => h _ (by omega)
    rw [expand,expand,he]
    split
    · apply ih (N := i+1) _ (Nat.lt_succ_self _)
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact ht j (by omega)
    exact ih ht (Nat.lt_succ_self _)

private structure Clamp where
  f : I → I
  cont : Continuous f
  zero : f 0 = 0
  one : f 1 = 1

private lemma clamp_at (a : Base) (N : ℕ) :
    ∃ h : Clamp, (∀ i < N, h.f (a.raw i) = a.raw i) ∧
      ∀ x : Raw, q x = a → ∀ i < N, ∀ᶠ u in 𝓝 (x i), h.f u = x i := by
  let S := insert 0 (insert 1 (a.raw '' Iic (2*N)))
  obtain ⟨f,hf,h⟩ := flatten S (((finite_Iic _).image _).insert _ |>.insert _)
  refine ⟨⟨f,hf,(h 0 (by simp [S])).self_of_nhds,(h 1 (by simp [S])).self_of_nhds⟩,
    fun i hi => (h _ (Or.inr (Or.inr ⟨i,by change i ≤ 2*N; omega,rfl⟩))).self_of_nhds,?_⟩
  intro x hx i hi
  apply h
  rcases range_expand x i with e|⟨j,hj,he⟩
  · exact Or.inr (Or.inl e)
  refine Or.inr (Or.inr ⟨j, by change j ≤ 2*N; omega, ?_⟩)
  rw [← hx]; exact he


private def Flat (h : Clamp) (a : Base) (N : ℕ) :=
  ∀ x : Raw, q x = a → ∀ i < N, ∀ᶠ u in 𝓝 (x i), h.f u = x i

private lemma flat_step {a : Base} {N : ℕ} {h : Clamp} (hf : Flat h a N) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Raw, dist (q x) a < r → Step x y r →
      ∀ i < N, h.f (x i) = h.f (y i) := by
  let U : Set (Raw × Raw) := {z | ∀ i < N, h.f (z.1 i) = h.f (z.2 i)}
  let F : Raw × Raw → ℝ := fun z => dist (q z.1) a +
    ∑ i ∈ Finset.range N, dist (z.1 i) (z.2 i)
  have hF : Continuous F := by unfold F; exact ((cont_q.comp continuous_fst).dist continuous_const).add (by fun_prop)
  have good (z : Raw × Raw) (he : F z ≤ 0) : z ∈ interior U := by
    have hn := Finset.sum_nonneg (s := Finset.range N)
      (f := fun i => dist (z.1 i) (z.2 i)) fun _ _ => dist_nonneg
    unfold F at he
    have ha : q z.1 = a := dist_le_zero.mp (by linarith)
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 z, ∀ i < N, h.f (p.1 i) = h.f (p.2 i)
    refine (eventually_all_finite (Set.finite_Iio N)).mpr fun i hi => ?_
    have hle := Finset.single_le_sum (f := fun j => dist (z.1 j) (z.2 j))
      (fun _ _ => dist_nonneg) (Finset.mem_range.mpr (show i < N from hi))
    have hi' : z.2 i = z.1 i := (dist_le_zero.mp (by linarith [dist_nonneg (x := q z.1) (y := a)] : dist (z.1 i) (z.2 i) ≤ 0)).symm
    have h₁ : Tendsto (fun p : Raw × Raw => p.1 i) (𝓝 z) (𝓝 (z.1 i)) :=
      ((continuous_apply i).comp continuous_fst).tendsto _
    have h₂ : Tendsto (fun p : Raw × Raw => p.2 i) (𝓝 z) (𝓝 (z.1 i)) := by
      rw [← hi']; exact ((continuous_apply i).comp continuous_snd).tendsto _
    filter_upwards [h₁.eventually (hf _ ha i hi),h₂.eventually (hf _ ha i hi)]
      with p hp hp' using hp.trans hp'.symm
  let C := 1 + ∑ i ∈ Finset.range N, 2*w i
  have hc : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => by linarith [w_pos i])
  by_cases hne : (interior U)ᶜ.Nonempty
  · obtain ⟨z,hz,hm⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn
      hne hF.continuousOn
    have hz' : 0 < F z := lt_of_not_ge fun he => hz (good z he)
    let r := F z / C
    refine ⟨r,div_pos hz' hc,fun x y hx hy => ?_⟩
    have he : r*C = F z := div_mul_cancel₀ _ hc.ne'
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hy.param i)
    rw [← Finset.mul_sum] at hsum
    have hxy : (x,y) ∈ interior U := by
      by_contra hn
      have hle : F z ≤ F (x,y) := hm hn
      change F z ≤ dist (q x) a + ∑ i ∈ Finset.range N, dist (x i) (y i) at hle
      simp only [Subtype.dist_eq, Real.dist_eq] at hle
      unfold C at he
      linarith
    exact interior_subset hxy
  · refine ⟨1,one_pos,fun x y _ _ => ?_⟩
    have hp : (x,y) ∈ interior U := by_contradiction fun h' => hne ⟨(x,y),h'⟩
    exact interior_subset hp


/-- A mark travels at a fixed fractional position on a tile. Use half-open
tiles so even the endpoint convention is canonical. -/
private def spot (x : Raw) (i : ℕ) (t : ℝ) := pos x i + t*(1+(x i).val)

private lemma spot_bounds (x : Raw) (i : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    pos x i ≤ spot x i t ∧ spot x i t < pos x (i+1) := by
  unfold spot
  rw [pos_succ]
  have h : 0 < 1+(x i).val := by linarith [(x i).property.1]
  exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 h.le),
    add_lt_add_right (mul_lt_of_lt_one_left h ht.2) _⟩

private lemma spot_nonneg (x : Raw) (i : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ spot x i t :=
  (Nat.cast_nonneg i).trans ((pos_bounds x i).1.trans (spot_bounds x i ht).1)

private lemma find_spot (x : Raw) {u : ℝ} (hu : 0 ≤ u) :
    ∃ i t, t ∈ Ico (0:ℝ) 1 ∧ spot x i t = u := by
  have h : ∃ i, u < pos x (i+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt u
    exact ⟨n,hn.trans_le ((pos_bounds _ _).1.trans ((pos_mono _).monotone (Nat.le_succ _)))⟩
  let i := Nat.find h
  have h₁ : pos x i ≤ u := by
    by_contra! hs
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
      intro he; rw [he,pos_zero] at hs; exact not_lt_of_ge hu hs)
    rw [hj] at hs
    have he : i ≤ j := Nat.find_min' h hs
    omega
  have h₂ : u < pos x (i+1) := Nat.find_spec h
  rw [pos_succ] at h₂
  have hd : 0 < 1+(x i).val := by linarith [(x i).property.1]
  refine ⟨i,(u-pos x i)/(1+(x i).val),
    ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le, (div_lt_one hd).mpr (by linarith)⟩,?_⟩
  unfold spot
  rw [div_mul_cancel₀ _ hd.ne']
  ring

private lemma spot_inj {x : Raw} {i j : ℕ} {s t : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (h : spot x i s = spot x j t) :
    i = j ∧ s = t := by
  have he : i = j := by
    rcases lt_trichotomy i j with h'|h'|h'
    · exact False.elim (by linarith [(spot_bounds x i hs).2,(spot_bounds x j ht).1,
        (pos_mono x).monotone (show i+1 ≤ j from h')])
    · exact h'
    · exact False.elim (by linarith [(spot_bounds x j ht).2,(spot_bounds x i hs).1,
        (pos_mono x).monotone (show j+1 ≤ i from h')])
  subst j
  exact ⟨rfl, mul_right_cancel₀ (by linarith [(x i).property.1] : 1+(x i).val ≠ 0)
    (add_left_cancel h)⟩

private lemma spot_prepend (v : I) (x : Raw) (i : ℕ) (t : ℝ) :
    spot (prepend v x) (i+1) t = (1+v.val) + spot x i t := by
  unfold spot
  rw [shift_pos,add_assoc]; rfl

private lemma spot_expand (h : Clamp) (x : Raw) (i : ℕ) {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ j u, u ∈ Ico (0:ℝ) 1 ∧ spot (expand x) j u = spot x i t ∧
      spot (h.f ∘ expand x) j u = spot (h.f ∘ x) i t := by
  induction i generalizing x with
  | zero =>
    by_cases he : x 0 = 1
    · have hx : expand x 0 = 0 := by rw [expand,if_pos he]
      have hy : expand x 1 = 0 := by
        rw [expand, if_pos he, first _ _ zero_ne_one]; rfl
      rcases lt_or_ge (2*t) 1 with hl|hl
      · refine ⟨0,2*t,⟨by linarith [ht.1],hl⟩,?_⟩
        simp [spot,pos_zero,hx,he,h.zero,h.one]; ring
      refine ⟨1,2*t-1,⟨by linarith,by linarith [ht.2]⟩,?_⟩
      have hp (y : Raw) : pos y 1 = 1+(y 0).val := by
        rw [pos_succ,pos_zero,zero_add]
      simp [spot,hp,pos_zero,hx,hy,he,h.zero,h.one]; ring
    refine ⟨0,t,ht,?_⟩
    have hx : expand x 0 = x 0 := by rw [expand,if_neg he]
    simp [spot,pos_zero,hx]
  | succ i ih =>
    obtain ⟨j,u,hu,h₁,h₂⟩ := ih (drop x)
    have e (f : I → I) (v : I) (y : Raw) : f ∘ prepend v y = prepend (f v) (f ∘ y) := by
      funext n; cases n <;> rfl
    have eh : spot (h.f ∘ x) (i+1) t = (1+(h.f (x 0)).val) + spot (h.f ∘ drop x) i t :=
      (congrArg (fun y => spot (h.f ∘ y) (i+1) t) (unpack x).symm).trans
        (by rw [e,spot_prepend])
    have ex : spot x (i+1) t = (1+(x 0).val) + spot (drop x) i t :=
      (congrArg (fun y => spot y (i+1) t) (unpack x).symm).trans (spot_prepend ..)
    by_cases he : x 0 = 1
    · have hx : expand x = prepend 0 (prepend 0 (expand (drop x))) :=
        (congrArg expand (unpack x).symm).trans (by rw [he,split_one])
      refine ⟨j+2,u,hu,?_,?_⟩
      · rw [hx,spot_prepend,spot_prepend,h₁,ex,he]; simp; ring
      · rw [hx,e,e,spot_prepend,spot_prepend,h₂,eh,he,h.zero,h.one]; simp; ring
    have hx := (congrArg expand (unpack x).symm).trans (first _ _ he)
    exact ⟨j+1,u,hu,by rw [hx,spot_prepend,h₁,ex],by rw [hx,e,spot_prepend,h₂,eh]⟩


/-- The height coordinate slows down far out on the ray. -/
private def H (s : ℝ) := Real.log (1 + Real.log (s+1))

private lemma H_nonneg {s} (hs : 0 ≤ s) : 0 ≤ H s :=
  Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : 1 ≤ s+1)])

private lemma H_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : H s < H t := by
  have hl := Real.log_nonneg (by linarith : 1 ≤ s+1)
  exact Real.log_lt_log (by linarith)
    (add_lt_add_right (Real.log_lt_log (by linarith) (by linarith)) _)

private lemma H_pos_unique {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : H s = H t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((H_lt hs h).ne he)
  · exact h
  exact False.elim ((H_lt ht h).ne he.symm)

private lemma H_surj {u : ℝ} (hu : 0 ≤ u) : ∃ s, 0 ≤ s ∧ H s = u := by
  have h : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu)
  exact ⟨Real.exp (Real.exp u - 1) - 1, sub_nonneg.mpr (Real.one_le_exp_iff.mpr h),
    by simp [H,add_sub_cancel]⟩

private lemma H_large (M : ℝ) : ∃ N : ℕ, M < H N := by
  obtain ⟨s,hs,he⟩ := H_surj (le_max_right M 0)
  obtain ⟨n,hn⟩ := exists_nat_gt s
  exact ⟨n, (le_max_left M 0).trans_lt (he ▸ H_lt hs hn)⟩

private lemma log_le {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y-x ≤ r*x) :
    Real.log y ≤ Real.log x + r := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have hd : y/x ≤ r+1 := (div_le_iff₀ hx).mpr (by linarith)
  linarith

private lemma H_step {x y r} (h : Step x y r) {i : ℕ} {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    H (spot y i t) ≤ H (spot x i t) + r := by
  have hx := (pos_bounds x i).1.trans (spot_bounds x i ht).1
  have hn := spot_nonneg x i ht
  have hn' := spot_nonneg y i ht
  have h₁ := (abs_le.mp (h.bound i)).1
  have h₂ := (abs_le.mp (h.2 i)).1
  rw [pos_succ,pos_succ] at h₂
  have h₃ : spot y i t - spot x i t ≤ r*w i := by
    unfold spot
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2.le),
      mul_le_mul_of_nonneg_left h₂ ht.1]
  have hv : 0 < spot x i t + 1 := by linarith
  have hv' : 0 < spot y i t + 1 := by linarith
  have hp := Real.log_nonneg (show 1 ≤ spot x i t + 1 by linarith)
  have hp' := Real.log_nonneg (show 1 ≤ spot y i t + 1 by linarith)
  have hb : w i ≤ (1+Real.log (spot x i t + 1)) * (spot x i t + 1) := by
    rw [mul_comm]
    exact mul_le_mul (by linarith)
      (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
      (by linarith [Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by simp)]) hv.le
  apply log_le (by linarith) (by linarith)
  have hl := log_le hv hv' (r := r*(1+Real.log (spot x i t + 1)))
    (by linarith [mul_le_mul_of_nonneg_left hb h.1])
  linarith

private def label (h : Clamp) (a : Base) (u : ℝ) : ℝ :=
  if hu : 0 ≤ u then
    let e := find_spot a.raw (H_surj hu).choose_spec.1
    H (spot (h.f ∘ a.raw) e.choose e.choose_spec.choose)
  else u

private lemma label_raw (h : Clamp) (a : Base) (i : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    label h a (H (spot a.raw i t)) = H (spot (h.f ∘ a.raw) i t) := by
  have hp := spot_nonneg a.raw i ht
  have hu := H_nonneg hp
  let e := find_spot a.raw (H_surj hu).choose_spec.1
  obtain ⟨hs,he⟩ := e.choose_spec.choose_spec
  have hf := H_pos_unique (H_surj hu).choose_spec.1 hp (H_surj hu).choose_spec.2
  obtain ⟨hi,hj⟩ := spot_inj hs ht (he.trans hf)
  unfold label
  rw [dif_pos hu]
  change H (spot _ e.choose e.choose_spec.choose) = _
  rw [hj,hi]

private lemma label_spot (h : Clamp) (x : Raw) (i : ℕ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    label h (q x) (H (spot x i t)) = H (spot (h.f ∘ x) i t) := by
  obtain ⟨j,u,hu,hu',he⟩ := spot_expand h x i ht
  rw [← hu', ← he]
  exact label_raw h (q x) j hu

private lemma label_inj (h : Clamp) (a : Base) : Function.Injective (label h a) := by
  have hn (u : ℝ) (hu : 0 ≤ u) :
      ∃ i t, t ∈ Ico (0:ℝ) 1 ∧ u = H (spot a.raw i t) ∧
        label h a u = H (spot (h.f ∘ a.raw) i t) := by
    obtain ⟨s,hs,rfl⟩ := H_surj hu
    obtain ⟨i,t,ht,rfl⟩ := find_spot a.raw hs
    exact ⟨i,t,ht,rfl,label_raw h a i ht⟩
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 ≤ label h a u := by
    obtain ⟨_,_,ht,_,he⟩ := hn u hu
    exact he.symm ▸ H_nonneg (spot_nonneg _ _ ht)
  intro u v he
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · obtain ⟨i,t,ht,eu,hu'⟩ := hn _ hu
    obtain ⟨j,s,hs,ev,hv'⟩ := hn _ hv
    rw [hu',hv'] at he
    obtain ⟨rfl,rfl⟩ := spot_inj ht hs (H_pos_unique
      (spot_nonneg _ _ ht) (spot_nonneg _ _ hs) he)
    exact eu.trans ev.symm
  · have e : label h a v = v := dif_neg hv
    linarith [hp u hu]
  · have e : label h a u = u := dif_neg hu
    linarith [hp v hv]
  · simpa [label,hu,hv] using he


private inductive Flight : Base → Base → ℝ → ℝ → ℝ → Prop
  | fly {x y : Raw} {r : ℝ} (h : Step x y r) (i : ℕ) {t} (ht : t ∈ Ico (0:ℝ) 1) :
    Flight (q x) (q y) r (H (spot x i t)) (H (spot y i t))
  | neg {x y : Raw} {r u : ℝ} (h : Step x y r) (hn : u < 0) :
    Flight (q x) (q y) r u u
  | join {a b c : Base} {r s u v w : ℝ} :
    Flight a b r u v → Flight b c s v w → Flight a c (r+s) u w

private lemma can_fly {a b : Base} {r} (h : Chain a b r) (u : ℝ) :
    ∃ v, Flight a b r u v := by
  induction h generalizing u with
  | @move x y r h =>
    rcases lt_or_ge u 0 with hu|hu
    · exact ⟨_,.neg h hu⟩
    obtain ⟨s,hs,rfl⟩ := H_surj hu
    obtain ⟨i,t,ht,rfl⟩ := find_spot x hs
    exact ⟨_,.fly h i ht⟩
  | join _ _ ih ik =>
    obtain ⟨v,hv⟩ := ih u
    obtain ⟨t,ht⟩ := ik v
    exact ⟨_,hv.join ht⟩

private lemma Flight.bound {a b r u v} (h : Flight a b r u v) :
    dist a b ≤ r ∧ v ≤ u+r := by
  induction h with
  | fly h _ ht => exact ⟨step_le h, H_step h ht⟩
  | neg h _ => exact ⟨step_le h, le_add_of_nonneg_right h.1⟩
  | join _ _ i j =>
    exact ⟨(dist_triangle _ _ _).trans (add_le_add i.1 j.1),by linarith [i.2,j.2]⟩

private lemma spot_dep {x y : Raw} {i : ℕ} {t : ℝ}
    (h : ∀ j ≤ i, x j = y j) : spot x i t = spot y i t := by
  have he : pos x i = pos y i := Finset.sum_congr rfl fun j hj => by
    rw [h j (Finset.mem_range.mp hj).le]
  unfold spot; rw [he,h i le_rfl]

private def Stable (a : Base) (M r : ℝ) (h : Clamp) := ∀ b c s u v,
  Flight b c s u v → dist b a + s < r → u+s ≤ M → label h b u = label h c v

private lemma stability (a : Base) (M : ℝ) : ∃ r, 0 < r ∧ ∃ h, Stable a M r h := by
  obtain ⟨N,hN⟩ := H_large M
  obtain ⟨h,_,hf⟩ := clamp_at a N
  obtain ⟨r,hr,hf'⟩ := flat_step (h := h) (a := a) (N := N) hf
  refine ⟨r,hr,h,?_⟩
  intro b c s u v f
  induction f with
  | @fly x y s hxy i t ht =>
    intro hd hu
    have hi : i < N := by
      by_contra! hn
      have hni : (N:ℝ) ≤ i := by exact_mod_cast hn
      have hsi := (pos_bounds x i).1.trans (spot_bounds x i ht).1
      have he : H N ≤ H (spot x i t) := by
        rcases (hni.trans hsi).eq_or_lt with e|e
        · exact (congrArg H e).le
        · exact (H_lt (Nat.cast_nonneg _) e).le
      linarith [hxy.1]
    have he := hf' x y (by linarith [hxy.1]) ⟨hr.le,fun j =>
      (hxy.2 j).trans (mul_le_mul_of_nonneg_right
        (by linarith [dist_nonneg (x := q x) (y := a)]) (w_pos j).le)⟩
    rw [label_spot h x i ht,label_spot h y i ht]
    exact congrArg H (spot_dep (fun j hj => he j (hj.trans_lt hi)))
  | neg _ hn =>
    intro _ _
    simp [label,not_le.mpr hn]
  | @join b c d s t u v w f g ih ik =>
    intro hd hu
    have ht := dist_nonneg.trans g.bound.1
    exact (ih (by linarith) (by linarith)).trans
      (ik (by linarith [f.bound.1,dist_triangle c b a,dist_comm b c])
        (by linarith [f.bound.2]))

private def Select (a b : Base) (u v : ℝ) :=
  ∀ ε : ℝ, dist a b < ε → ∃ s, s < ε ∧ Flight a b s u v

private def taxi (a b : Base) (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ v, Select a b u v then h.choose else u

private lemma ride {a : Base} {M r : ℝ} {h : Clamp} (hf : Stable a (M+2) r h)
    {b c : Base} {u : ℝ} (hb : dist b a < r/2) (hd : dist b c < min (r/2) 1)
    (hu : u ≤ M+1) :
    label h b u = label h c (taxi b c u) ∧ taxi b c u ≤ u + dist b c := by
  let d := min (r/2) 1
  have small (s v) (hs : s < d) (hv : Flight b c s u v) :
      label h b u = label h c v := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    exact hf b c s u v hv (by linarith) (by linarith)
  obtain ⟨s,hs,hs'⟩ := approx hd
  obtain ⟨v,hv⟩ := can_fly hs u
  have he : ∃ v, Select b c u v := by
    refine ⟨v,fun ε hε => ?_⟩
    obtain ⟨t,ht,ht'⟩ := approx (lt_min hε hd)
    obtain ⟨w,hw⟩ := can_fly ht u
    obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
    have ew := label_inj h c ((small t w ht₂ hw).symm.trans (small s v hs' hv))
    exact ⟨t,ht₁,ew ▸ hw⟩
  have ht : Select b c u (taxi b c u) := by
    classical
    unfold taxi
    rw [dif_pos he]
    exact he.choose_spec
  obtain ⟨t,ht₁,ht₂⟩ := ht _ hd
  refine ⟨small _ _ ht₁ ht₂, ?_⟩
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := ht (taxi b c u-u) (by linarith)
  linarith [hw'.bound.2]


private lemma rules (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ Law taxi M δ ∧
    ∀ a b s u v, Flight a b s u v → s < δ → u ≤ M → taxi a b u = v := by
  choose r hr h hh using fun a => stability a (M+2)
  let d := fun a => min (r a/6) (1/3)
  have hd (a) : 0 < d a := lt_min (by linarith [hr a]) (by norm_num)
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ.prod (isCompact_singleton (x := (0:ℝ))))
    (fun a => (show IsOpen (ball (a,(0:ℝ)) (d a)) from isOpen_ball))
    (by rintro ⟨a,t⟩ ⟨_,ht⟩; change t = 0 at ht; subst t
        exact mem_iUnion.mpr ⟨a,mem_ball_self (hd a)⟩)
  let η := min δ (1/2)
  have hη : 0 < η := lt_min hδ (by norm_num : (0:ℝ)<1/2)
  have hη' : η ≤ δ := min_le_left ..
  have hη'' : η ≤ 1/2 := min_le_right ..
  have control (x : Base) : ∃ a, η ≤ r a/6 ∧ ∀ y z, dist x y < η → dist x z < η →
      dist y a < r a/2 ∧ dist y z < min (r a/2) 1 := by
    obtain ⟨a,hsub⟩ := hc (x,0) ⟨trivial,rfl⟩
    have ha : ball x δ ⊆ ball a (d a) := by
      intro y hy
      have h : (y,(0:ℝ)) ∈ ball (x,0) δ := by
        simpa [mem_ball,Prod.dist_eq,dist_nonneg] using mem_ball.mp hy
      exact lt_of_le_of_lt (le_max_left _ _) (show max (dist y a) (dist (0:ℝ) 0) < d a by
        simpa only [mem_ball,Prod.dist_eq] using hsub h)
    refine ⟨a,?_,fun y z hy hz => ?_⟩
    · by_contra! hn
      have hn' : 0 < r a/6 := by linarith [hr a]
      have h : (x,r a/6) ∈ ball (x,(0:ℝ)) δ := by
        simp only [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos hn']
        exact max_lt hδ (hn.trans_le hη')
      have hh := mem_ball.mp (hsub h)
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hn'] at hh
      exact (lt_irrefl _) ((lt_min_iff.mp (max_lt_iff.mp hh).2).1)
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (mem_ball.mp (ha (mem_ball.mpr
      (show dist y x < δ by rw [dist_comm]; exact hy.trans_le hη'))))
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (mem_ball.mp (ha (mem_ball.mpr
      (show dist z x < δ by rw [dist_comm]; exact hz.trans_le hη'))))
    exact ⟨by linarith [hr a],lt_min (by linarith [dist_triangle_right y z a,hr a])
      (by linarith [dist_triangle_right y z a])⟩
  refine ⟨η,hη,?_,?_⟩
  · intro x y z u hu hxy _ hxz
    obtain ⟨a,har,ha⟩ := control x
    have hxx : dist x x < η := by simpa using hη
    have run (b c : Base) (hb : dist x b < η) (hc : dist x c < η) :=
      fun v hv => ride (M := M) (u := v) (hh a) (ha b c hb hc).1 (ha b c hb hc).2 hv
    have he := run x y hxx hxy u (by linarith)
    have hf := run y z hxy hxz (taxi x y u) (by linarith [he.2])
    have hg := run x z hxx hxz u (by linarith)
    exact ⟨label_inj _ _ (run x x hxx hxx u (by linarith)).1.symm,he.2,
      label_inj _ _ ((he.1.trans hf.1).symm.trans hg.1)⟩
  intro x y s u v hf hs hu
  obtain ⟨a,har,ha⟩ := control x
  have hxx : dist x x < η := by simpa using hη
  obtain ⟨h₁,h₂⟩ := ha x y hxx (hf.bound.1.trans_lt hs)
  have he := ride (M := M) (u := u) (hh a) h₁ h₂ (by linarith)
  -- For a non-minimal journey the total cost also has to fit in the
  -- chart. Use a common lower bound on the radii.
  exact label_inj _ _ (he.1.symm.trans (hh a x y s u v hf (by linarith) (by linarith)))


private def motion : Transport Base where
  T := taxi
  small M := by
    obtain ⟨δ,hδ,h,_⟩ := rules M
    exact ⟨δ,hδ,h⟩

private def emptyRay : Raw := fun _ => 0
private def changeTile (n : ℕ) (t : I) : Raw := fun i => if i = n then t else 0

private lemma change_pos (n : ℕ) (t : I) (j : ℕ) :
    pos (changeTile n t) j = j + (if n < j then t.val else (0:ℝ)) := by
  have h (i) : (changeTile n t i).val = if i = n then t.val else 0 := by
    unfold changeTile; split <;> rfl
  simp [pos,h,Finset.sum_add_distrib]

private lemma change_step (n : ℕ) (s t : I) :
    Step (changeTile n s) (changeTile n t) (dist s t / w n) := by
  have h := w_pos n
  have he := div_nonneg (dist_nonneg (x := s) (y := t)) h.le
  refine ⟨he,fun i => ?_⟩
  rw [change_pos,change_pos]
  split
  · rename_i hn
    rw [add_sub_add_left_eq_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_left (w_mono (Nat.le_of_lt_succ hn)) he)
    rw [div_mul_cancel₀ _ h.ne',Subtype.dist_eq,Real.dist_eq]
  · rw [sub_self,abs_zero]
    exact mul_nonneg he (w_pos i).le

private lemma change_end (n : ℕ) : q (changeTile n 1) = q emptyRay := by
  have h₀ : expand emptyRay = emptyRay := fixed (fun _ => zero_ne_one)
  have he : expand (changeTile n 1) = emptyRay := by
    induction n with
    | zero =>
      have e : changeTile 0 1 = prepend 1 emptyRay := by
        funext i; cases i <;> simp [changeTile,prepend,emptyRay]
      rw [e,split_one,h₀]
      funext i; cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    | succ n ih =>
      have e : changeTile (n+1) 1 = prepend 0 (changeTile n 1) := by
        funext i; cases i <;> simp [changeTile,prepend]
      rw [e,first _ _ zero_ne_one,ih]
      funext i; cases i <;> rfl
  exact base_ext (he.trans h₀.symm)

private lemma loop (n : ℕ) : motion.Arc (q emptyRay)
    (H ((n:ℝ)+1)) (H (((n+1:ℕ):ℝ)+1)) (1/w n) := by
  let f (t : I) := changeTile n t
  let u (t : I) := H (spot (f t) (n+1) 0)
  have hu (t) : u t = H (↑(n+1:ℕ) + t.val) := by
    simp [u,spot,f,change_pos]
  let M := H (((n+1:ℕ):ℝ)+1)
  have hb (t : I) : u t ≤ M := by
    rw [hu]
    rcases t.property.2.eq_or_lt with e|e
    · rw [e]
    · unfold M
      exact (H_lt (add_nonneg (Nat.cast_nonneg _) t.property.1) (by linarith)).le
  obtain ⟨δ,hδ,_,h⟩ := rules M
  have hw := w_pos n
  refine ⟨q ∘ f,u,M,δ*w n,mul_pos hδ hw,by positivity,?_,change_end n,
    by simp [hu],by simp [hu],hb,?_,?_⟩
  · have he : f 0 = emptyRay := by funext; simp [f,changeTile,emptyRay]
    rw [Function.comp_apply,he]
  · intro i j
    exact (step_le (change_step _ _ _)).trans_eq (by ring)
  · intro i j hij
    exact h _ _ _ _ _ (.fly (change_step n i j) (n+1) (show 0 ∈ Ico (0:ℝ) 1 from
      ⟨le_rfl,one_pos⟩)) ((div_lt_iff₀ hw).mpr hij) (hb i)

private lemma loops : motion.Loops := by
  refine ⟨q emptyRay, fun n => H ((n:ℝ)+1), fun n => 1/w n, loop, ?_, ?_⟩
  · intro n
    exact (H_lt (by positivity) (by push_cast; linarith)).ne
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hw : (n:ℝ)+1 ≤ w n := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.log_nonneg (by simp)))
  exact ⟨n,(div_lt_iff₀ (w_pos n)).mpr (by
    linarith [(div_lt_iff₀ hε).mp (show 1/ε < w n by linarith)])⟩


private lemma agree_small (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ a b : Base, (∀ i < N, a.raw i = b.raw i) → dist a b < ε := by
  obtain ⟨N,hN⟩ := tail_bound (half_pos he)
  refine ⟨N,fun a b h => ?_⟩
  have hs : Step a.raw b.raw (ε/2) := by
    refine ⟨(half_pos he).le, fun i => ?_⟩
    rcases lt_or_ge i N with hi|hi
    · have heq : pos a.raw (i+1) = pos b.raw (i+1) := Finset.sum_congr rfl
        fun j hj => by rw [h j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hi)]
      rw [heq,sub_self,abs_zero]
      exact mul_nonneg (half_pos he).le (w_pos i).le
    exact hN _ _ _ hi
  have hh := step_le hs
  rw [canonical, canonical] at hh
  exact hh.trans_lt (half_lt_self he)

private def put (v : I) (b : Base) := q (prepend v b.raw)

private lemma put_raw (v : I) (b : Base) (hv : v ≠ 1) :
    (put v b).raw = prepend v b.raw :=
  (first v _ hv).trans (congrArg (prepend v) (fixed b.norm))

private lemma put_q (v : I) (x : Raw) : put v (q x) = q (prepend v x) := by
  apply base_ext
  change expand (prepend v (expand x)) = expand (prepend v x)
  by_cases hv : v = 1
  · rw [hv,split_one,split_one,fixed (normalized x)]
  rw [first _ _ hv, first _ _ hv, fixed (normalized x)]

private lemma put_one (b : Base) : put 1 b = put 0 (put 0 b) := by
  rw [put, put, put_raw _ _ zero_ne_one]
  exact base_ext ((split_one _).trans (by
    change _ = expand (prepend 0 (prepend 0 b.raw))
    rw [first _ _ zero_ne_one,first _ _ zero_ne_one]))

private def qprod (z : I × Raw) : I × Base := (z.1,q z.2)

private lemma descend {Y : Type} [TopologicalSpace Y] (f : I × Base → Y)
    (hc : Continuous (f ∘ qprod)) : Continuous f := by
  have h : Continuous qprod := continuous_fst.prodMk (cont_q.comp continuous_snd)
  exact (h.isClosedMap.isQuotientMap h
    (fun z => ⟨(z.1,z.2.raw),Prod.ext rfl (canonical _)⟩)).continuous_iff.mpr hc

private lemma put_cont {Z : Type} [TopologicalSpace Z] {v : Z → I} {b : Z → Base}
    (hv : Continuous v) (hb : Continuous b) : Continuous (fun z => put (v z) (b z)) := by
  have h : Continuous (fun p : I × Base => put p.1 p.2) := by
    apply descend
    have e : (fun p : I × Base => put p.1 p.2) ∘ qprod =
        q ∘ fun p : I × Raw => prepend p.1 p.2 := funext fun _ => put_q _ _
    rw [e]
    apply cont_q.comp
    apply continuous_pi
    intro i
    cases i with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  exact h.comp (hv.prodMk hb)

private def slide (n : ℕ) : I × Base → Base :=
  match n with
  | 0 => fun z => put 0 z.2
  | n+1 => fun z => if z.1.val ≤ 1/2 then
      put (projIcc 0 1 zero_le_one (2*z.1.val)) z.2
    else put 0 (slide n (projIcc 0 1 zero_le_one (2*z.1.val-1),z.2))

private lemma slide_zero (n : ℕ) (x : Base) : slide n (0,x) = put 0 x := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [slide]
    rw [if_pos (by norm_num)]
    exact congrArg (fun u => put u x) (projIcc_of_le_left _ (by norm_num))

private lemma slide_one (n : ℕ) (x : Base) :
    slide (n+1) (1,x) = put 0 (slide n (1,x)) := by
  simp only [slide]
  rw [if_neg (by norm_num)]
  have he : projIcc (0:ℝ) 1 zero_le_one (2*(1:I).val-1) = (1:I) :=
    projIcc_of_right_le _ (by norm_num)
  rw [he]

private lemma slide_cont (n : ℕ) : Continuous (slide n) := by
  induction n with
  | zero => exact put_cont continuous_const continuous_snd
  | succ n ih =>
    rw [slide]
    apply Continuous.if_le (put_cont (continuous_projIcc.comp (by fun_prop)) continuous_snd)
      (put_cont continuous_const (ih.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
        continuous_snd))) (by fun_prop) continuous_const
    intro z hz
    have hl : projIcc 0 1 zero_le_one (2*z.1.val) = (1:I) :=
      projIcc_of_right_le _ (by linarith)
    have hr : projIcc 0 1 zero_le_one (2*z.1.val-1) = (0:I) :=
      projIcc_of_le_left _ (by linarith)
    simp only [Function.comp_apply,hl,hr,slide_zero,put_one]

private lemma slide_agree (k : ℕ) {n m : ℕ} (hn : k ≤ n) (hm : k ≤ m) (z : I × Base) :
    ∀ i < k, (slide n z).raw i = (slide m z).raw i := by
  induction k generalizing n m z with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [slide]; split
        · intro _ _; rfl
        · rw [put_raw _ _ zero_ne_one, put_raw _ _ zero_ne_one]
          intro i hi
          cases i with
          | zero => rfl
          | succ i => exact ih (n := n) (m := m) (by omega) (by omega) _ i (by omega)

private lemma slide_limit :
    ∃ g : I × Base → Base, Continuous g ∧ (∀ b, g (0,b) = put 0 b) ∧
      ∀ b, g (1,b) = q emptyRay := by
  have hc (z : I × Base) : CauchySeq (fun n => slide n z) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨k,h⟩ := agree_small _ he
    exact ⟨k,fun n hn m hm => h _ _ (slide_agree k hn hm z)⟩
  choose g hg using fun z => cauchySeq_tendsto_of_complete (hc z)
  have hu : TendstoUniformly slide g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    obtain ⟨k,h⟩ := agree_small _ (half_pos he)
    filter_upwards [eventually_ge_atTop k] with n hn
    intro z
    apply lt_of_le_of_lt _ (half_lt_self he)
    exact le_of_tendsto ((hg z).dist tendsto_const_nhds)
      ((eventually_ge_atTop k).mono fun m hm => (h _ _ (slide_agree k hm hn z)).le)
  refine ⟨g,hu.continuous (Frequently.of_forall slide_cont),fun b => ?_,fun b => ?_⟩
  · exact tendsto_nhds_unique (hg (0,b)) (tendsto_const_nhds.congr (fun n => (slide_zero n b).symm))
  apply tendsto_nhds_unique (hg (1,b))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,h⟩ := agree_small _ he
  filter_upwards [eventually_ge_atTop k] with n hn
  apply h
  have heq : (q emptyRay).raw = emptyRay := fixed (fun _ => zero_ne_one)
  rw [heq]
  intro i hi
  suffices ∀ i < n, (slide n (1,b)).raw i = 0 from this i (hi.trans_le hn)
  clear hn hi i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [slide_one,put_raw _ _ zero_ne_one]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)


private lemma map_prepend (f : I → I) (u : I) (x : Raw) :
    f ∘ prepend u x = prepend (f u) (f ∘ x) := by funext n; cases n <;> rfl

private lemma expand_map (h : Clamp) (x : Raw) :
    expand (h.f ∘ expand x) = expand (h.f ∘ x) := by
  funext n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    let y := drop x
    have e : x = prepend (x 0) y := (unpack x).symm
    have ex : h.f ∘ x = prepend (h.f (x 0)) (h.f ∘ y) :=
      (congrArg (fun x => h.f ∘ x) e).trans (map_prepend ..)
    rw [ex]
    have pair :
        prepend 0 (prepend 0 (expand (h.f ∘ expand y))) n =
        prepend 0 (prepend 0 (expand (h.f ∘ y))) n := by
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ k => exact ih k (by omega) y
    by_cases hx : x 0 = 1
    · have ey : expand x = prepend 0 (prepend 0 (expand y)) :=
        (congrArg expand e).trans (by rw [hx,split_one])
      rw [ey,map_prepend,map_prepend,h.zero,hx,h.one,split_one,first _ _ zero_ne_one,
        first _ _ zero_ne_one]
      exact pair
    have ey := (congrArg expand e).trans (first _ _ hx)
    rw [ey,map_prepend]
    by_cases hf : h.f (x 0) = 1
    · rw [hf,split_one,split_one]; exact pair
    rw [first _ _ hf,first _ _ hf]
    cases n with
    | zero => rfl
    | succ k => exact ih k (by omega) y

private def clampTime (h : Clamp) (t : I) : Clamp where
  f v := blend t v (h.f v)
  cont := continuous_blend continuous_const continuous_id h.cont
  zero := by rw [h.zero,blend_same]
  one := by rw [h.one,blend_same]

private def deform (h : Clamp) (z : I × Base) : Base :=
  q ((clampTime h z.1).f ∘ z.2.raw)

private lemma deform_cont (h : Clamp) : Continuous (deform h) := by
  apply descend
  have he : deform h ∘ qprod = q ∘
      fun z : I × Raw => (clampTime h z.1).f ∘ z.2 :=
    funext fun z => base_ext (expand_map _ _)
  rw [he]
  apply cont_q.comp
  apply continuous_pi
  intro i
  exact continuous_blend continuous_fst ((continuous_apply i).comp continuous_snd)
    (h.cont.comp ((continuous_apply i).comp continuous_snd))

private lemma deform_zero (h : Clamp) (a : Base) : deform h (0,a) = a := by
  have he : (clampTime h 0).f ∘ a.raw = a.raw := funext fun i => blend_zero _ _
  exact (congrArg q he).trans (canonical a)

private lemma deform_pre {h : Clamp} {a : Base} {n : ℕ}
    (he : ∀ i < n, h.f (a.raw i) = a.raw i) (t : I) :
    ∀ i < n, (deform h (t,a)).raw i = a.raw i := by
  have hh : ∀ i < n, ((clampTime h t).f ∘ a.raw) i = a.raw i := by
    intro i hi; change blend t _ _ = _; rw [he i hi,blend_same]
  intro i hi
  exact (expand_dep hh i hi).trans (congrFun (fixed a.norm) i)

private lemma deform_end {h : Clamp} {a : Base} {n : ℕ}
    (hf : Flat h a n) :
    ∀ᶠ b in 𝓝 a, ∀ i < n, (deform h (1,b)).raw i = a.raw i := by
  let U := {x : Raw | ∀ i < n, (deform h (1,q x)).raw i = a.raw i}
  have hu (x : Raw) (hx : q x = a) : x ∈ interior U := by
    rw [mem_interior_iff_mem_nhds]
    have hh : ∀ᶠ y in 𝓝 x, ∀ i < n, h.f (y i) = x i :=
      (eventually_all_finite (Set.finite_Iio n)).mpr fun i hi =>
        ((continuous_apply i).tendsto x).eventually (hf _ hx _ hi)
    have e (y : Raw) : (deform h (1,q y)).raw = expand (h.f ∘ y) := by
      have he' : (clampTime h 1).f = h.f := funext fun _ => blend_one _ _
      change expand ((clampTime h 1).f ∘ expand y) = _
      rw [he',expand_map]
    filter_upwards [hh] with y hy
    intro i hi
    rw [e]
    exact (expand_dep (x := h.f ∘ y) hy i hi).trans
      (congrArg (fun b : Base => b.raw i) hx)
  have hc : IsClosed (q '' (interior U)ᶜ) := cont_q.isClosedMap _ isOpen_interior.isClosed_compl
  have hm : a ∈ (q '' (interior U)ᶜ)ᶜ := by
    rintro ⟨x,hx,hq⟩; exact hx (hu x hq)
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with b hb
  have hb' : b.raw ∈ interior U := by_contradiction fun h' => hb ⟨_,h',canonical b⟩
  have hp : b.raw ∈ U := interior_subset hb'
  simpa only [U,mem_ofPred_eq,canonical] using hp


private def front (a : Base) : ℕ → Base → Base
  | 0 => id
  | n+1 => fun b => front a n (put (a.raw n) b)

private lemma front_cont (a : Base) (n : ℕ) : Continuous (front a n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (put_cont continuous_const continuous_id)

private lemma front_raw (a : Base) (n : ℕ) (b : Base) (i : ℕ) :
    (front a n b).raw i = if i < n then a.raw i else b.raw (i-n) := by
  induction n generalizing b with
  | zero => simp [front]
  | succ n ih =>
    change (front a n (put (a.raw n) b)).raw i = _
    rw [ih,put_raw _ _ (a.norm n)]
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [if_pos hi, if_pos (by omega)]
    · rw [if_neg (lt_irrefl _),Nat.sub_self,if_pos (Nat.lt_succ_self _)]; rfl
    rw [if_neg (by omega),if_neg (by omega),
      show i-n=i-(n+1)+1 by omega]; rfl

private lemma front_emb (a : Base) (n : ℕ) : IsEmbedding (front a n) := by
  apply IsClosedEmbedding.isEmbedding
  apply (front_cont a n).isClosedEmbedding
  intro x y he
  apply base_ext
  funext i
  have h := congrArg (fun b => Base.raw b (i+n)) he
  simp only [front_raw,not_lt.mpr (Nat.le_add_left n i),↓reduceIte,Nat.add_sub_cancel] at h
  exact h

private def rest (n : ℕ) (b : Base) : Base :=
  ⟨fun i => b.raw (i+n),fun i => b.norm (i+n)⟩

private lemma front_rest {a b : Base} {n : ℕ} (h : ∀ i < n, b.raw i = a.raw i) :
    front a n (rest n b) = b := by
  apply base_ext; funext i
  rw [front_raw]
  split
  · exact (h i ‹_›).symm
  · simp [rest,Nat.sub_add_cancel (by omega : n ≤ i)]

private lemma contract : LocallyContractibleSpace Base := by
  intro a U hU
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := agree_small ε he
  have hfront (b : Base) : front a n b ∈ U := by
    apply hsub
    exact hn _ _ fun i hi => (front_raw a n b i).trans (if_pos hi)
  obtain ⟨h,heq,hflat⟩ := clamp_at a (n+1)
  have hsmall (t : I) : deform h (t,a) ∈ ball a ε :=
    hn _ _ (fun i hi => deform_pre heq t i (by omega))
  obtain ⟨_,W,_,hW,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := a)) (isOpen_ball.preimage (deform_cont h))
    (by rintro ⟨t,b⟩ ⟨_,hb⟩; change b = a at hb; subst b; exact hsmall t)
  let V := W ∩ {b : Base | ∀ i < n+1, (deform h (1,b)).raw i = a.raw i}
  have hv : V ∈ 𝓝 a := inter_mem (hW.mem_nhds (h₂ rfl)) (deform_end hflat)
  have hd (t : I) (b : V) : deform h (t,b.val) ∈ U :=
    hsub (h₃ (show (t,b.val) ∈ _ from ⟨h₁ trivial,b.property.1⟩))
  have hvu : V ⊆ U := fun b hb => deform_zero h b ▸ hd 0 ⟨b,hb⟩
  let r : V → Base := fun b => rest (n+1) (deform h (1,b.val))
  have hr (b : V) : front a (n+1) (r b) = deform h (1,b.val) := front_rest b.property.2
  have cr : Continuous r := (front_emb a (n+1)).continuous_iff.mpr
    (((deform_cont h).comp (continuous_const.prodMk continuous_subtype_val)).congr
      fun b => (hr b).symm)
  let F : C(V,U) := ⟨fun b => ⟨deform h (1,b.val), hd 1 b⟩,
    ((deform_cont h).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let G : C(V,U) := ⟨fun b => ⟨front a n (put 0 (r b)), hfront _⟩,
    ((front_cont a n).comp (put_cont continuous_const cr)).subtype_mk _⟩
  have hF : (ContinuousMap.inclusion hvu).Homotopic F := by
    refine ⟨⟨⟨fun p => ⟨deform h (p.1,p.2.val),hd _ _⟩,?_⟩,fun b =>
      Subtype.ext (deform_zero _ _),fun _ => rfl⟩⟩
    exact ((deform_cont h).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hG : F.Homotopic G := by
    let v : I × V → I := fun p => blend p.1 (a.raw n) 0
    have cv : Continuous v := continuous_blend continuous_fst continuous_const continuous_const
    refine ⟨⟨⟨fun p => ⟨front a n (put (v p) (r p.2)),hfront _⟩,
      ((front_cont a n).comp (put_cont cv (cr.comp continuous_snd))).subtype_mk _⟩,?_,?_⟩⟩
    · intro b
      apply Subtype.ext
      change front a n (put (blend 0 (a.raw n) 0) _) = _
      rw [blend_zero]
      exact hr b
    intro b
    apply Subtype.ext
    change front a n (put (blend 1 (a.raw n) 0) _) = _
    rw [blend_one]; rfl
  obtain ⟨g,cg,g0,g1⟩ := slide_limit
  refine ⟨V,hvu,hv,⟨front a n (q emptyRay),hfront _⟩,(hF.trans hG).trans ?_⟩
  refine ⟨⟨⟨fun p => ⟨front a n (g (p.1,r p.2)),hfront _⟩,
    ((front_cont a n).comp (cg.comp (continuous_fst.prodMk
      (cr.comp continuous_snd)))).subtype_mk _⟩,?_,?_⟩⟩
  · exact fun b => Subtype.ext (congrArg (front a n) (g0 (r b)))
  exact fun b => Subtype.ext (congrArg (front a n) (g1 (r b)))

end Tiling


/-!
For the enlargement, cones can be attached one vertex at a time. Each
cone contracts an earlier space to a new section over B. Inserting these
operations in their order of construction with a locally finite family of
bump functions avoids needing coordinate charts on abstract simplices.
-/
namespace Enlarge

private abbrev B := Tiling.Base
private def root : B := Tiling.q Tiling.emptyRay

private inductive N where
  | start : B → N
  | edge : N → N → I → N
  | tip : N → ℕ → B → N
  | side : N → ℕ → N → I → N
  | lim : (ℕ → N) → N

private def edge (a b : N) (t : I) : N :=
  if t = 0 then a else if t = 1 then b else .edge a b t

private def openI (t : I) := t ≠ 0 ∧ t ≠ 1

private lemma endpoints (t : I) : t = 0 ∨ t = 1 ∨ openI t := by
  unfold openI
  tauto

private def mid : I := ⟨1/2,by constructor <;> norm_num⟩
private lemma mid_open : openI mid := by
  constructor <;> intro h <;> have e := congrArg Subtype.val h <;> norm_num [mid] at e

private def Inside (t : I) : Prop := 0 < t.val ∧ t.val < 1
private lemma inside {t} (h : openI t) : Inside t :=
  ⟨lt_of_le_of_ne t.property.1 (fun e => h.1 (Subtype.ext e.symm)),
    lt_of_le_of_ne t.property.2 (fun e => h.2 (Subtype.ext e))⟩

private lemma edge_zero (a b : N) : edge a b 0 = a := if_pos rfl
private lemma edge_one (a b : N) : edge a b 1 = b := by simp [edge]
private lemma edge_open (a b : N) {t} (h : openI t) : edge a b t = .edge a b t :=
  (if_neg h.1).trans (if_neg h.2)

private abbrev Score := N → N → ℝ

private structure Scene where
  U : Set N
  age : N → Set N
  p : N → B
  b : Score
  c : Score
  rad : N → Set N → N → ℝ

private def Scene.d (S : Scene) (x y : N) := S.b x y + S.c x y
private def Scene.old (S : Scene) (w x : N) := w ∈ S.age x ∧ x ∉ S.age w
private def Scene.run (S : Scene) (a : N) (k : ℕ) (t : I) (x : N) : N :=
  if t = 0 then x else if t = 1 then .tip a k (S.p x) else .side a k x t

private def Scene.gap (S : Scene) (x y z : N) := S.c x y + S.c y z - S.c x z

private def Scene.bar (S : Scene) (a b : N) := N.edge a b mid ∈ S.U
private def Scene.online (S : Scene) (a b x : N) := S.bar a b ∧ ∃ t, x = edge a b t

private def Scene.onPair (S : Scene) (x y : N) :=
  ∃ a b, S.online a b x ∧ S.online a b y

private def Scene.aligned (S : Scene) (x y z : N) :=
  ∃ a b, S.online a b x ∧ S.online a b y ∧ S.online a b z

private structure Semi (U : Set N) (f : Score) : Prop where
  self : ∀ x ∈ U, f x x = 0
  flip : ∀ x ∈ U, ∀ y ∈ U, f x y = f y x
  tri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x z ≤ f x y + f y z

private lemma Semi.nonneg {U f} (h : Semi U f) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    0 ≤ f x y := by linarith [h.tri x hx y hy x hx,h.flip x hx y hy,h.self x hx]

private structure Sound (S : Scene) : Prop where
  sb : Semi S.U S.b
  sc : Semi S.U S.c
  pb : ∀ x ∈ S.U, ∀ y ∈ S.U, dist (S.p x) (S.p y) ≤ S.b x y
  sep : ∀ x ∈ S.U, ∀ y ∈ S.U, S.c x y = 0 → x = y
  small : ∀ x ∈ S.U, ∀ y ∈ S.U, S.b x y ≤ 1
  cap : ∀ x ∈ S.U, S.c x (.start root) ≤ 2
  base : ∀ x, N.start x ∈ S.U
  retract : ∀ x, S.p (.start x) = x
  initb : ∀ x y, S.b (.start x) (.start y) = dist x y
  initc : ∀ x y, S.c (.start x) (.start y) = dist x y / (1 + dist x y)

private def Done (S : Scene) (A : Set N) : Prop :=
  ∀ u : ℕ → N, (∀ n, u n ∈ A) →
    (∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, S.d (u i) (u j) < ε) →
    ∃ x ∈ A, Tendsto (fun n => S.d (u n) x) atTop (𝓝 0)

private structure Ages (S : Scene) : Prop where
  first : ∀ x ∈ S.U, ∀ z, N.start z ∈ S.age x
  mem : ∀ x ∈ S.U, x ∈ S.age x
  sub : ∀ x ∈ S.U, S.age x ⊆ S.U
  down : ∀ x ∈ S.U, ∀ y ∈ S.age x, S.age y ⊆ S.age x
  total : ∀ x ∈ S.U, ∀ y ∈ S.U, x ∈ S.age y ∨ y ∈ S.age x
  done : ∀ x ∈ S.U, Done S (S.age x)
  lim : ∀ u, N.lim u ∈ S.U → ∀ n, u n ∈ S.age (.lim u)

private structure Lines (S : Scene) : Prop where
  edge : ∀ a b t, N.edge a b t ∈ S.U → openI t ∧ S.bar a b
  born : ∀ a b, S.bar a b → a ≠ b ∧ S.old a (.edge a b mid) ∧ S.old b (.edge a b mid)
  whole : ∀ a b, S.bar a b → ∀ t, openI t →
    N.edge a b t ∈ S.U ∧ S.age (.edge a b t) = S.age (.edge a b mid)
  speed : ∀ a b, S.bar a b → ∀ i j,
    S.b (Enlarge.edge a b i) (Enlarge.edge a b j) = S.b a b * dist i j ∧
    S.c (Enlarge.edge a b i) (Enlarge.edge a b j) = S.c a b * dist i j
  apart : ∀ a b, S.bar a b → ∀ t, openI t → ∀ w ∈ S.U, S.old w (.edge a b mid) →
    S.c (Enlarge.edge a b t) w ≥ min t.val (1-t.val) * S.c a b
  distinct : ∀ a b a' b' x y, x ≠ y →
    S.online a b x → S.online a b y → S.online a' b' x → S.online a' b' y → a = a' ∧ b = b'
  straight : ∀ x ∈ S.U, ∀ y ∈ S.U, ∀ z ∈ S.U, x ≠ y → y ≠ z →
    S.gap x y z = 0 → S.aligned x y z


private def key (a : N) (k : ℕ) := N.tip a k root
private def err (k : ℕ) := 1 / ((k:ℝ)+1)

private structure Cones (S : Scene) : Prop where
  tips : ∀ a k z, N.tip a k z ∈ S.U → key a k ∈ S.U
  sides : ∀ a k x t, N.side a k x t ∈ S.U → key a k ∈ S.U
  anchor : ∀ a k, key a k ∈ S.U → S.old a (key a k)
  unique : ∀ a k b l, key a k ∈ S.U → key b l ∈ S.U →
    S.age (key a k) = S.age (key b l) → a = b ∧ k = l
  act : ∀ a k, key a k ∈ S.U → ∀ x ∈ S.U, S.old x (key a k) → ∀ t,
    S.run a k t x ∈ S.age (key a k) ∧ S.p (S.run a k t x) = S.p x
  lip : ∀ a k, key a k ∈ S.U → ∀ x ∈ S.U, S.old x (key a k) →
    ∀ y ∈ S.U, S.old y (key a k) → ∀ t u : I,
    S.d (S.run a k t x) (S.run a k u y) ≤ 20*(dist t u + S.d x y)
  bound : ∀ a k, key a k ∈ S.U → ∀ x ∈ S.U, S.old x (key a k) →
    ∀ w ∈ S.U, S.old w (key a k) → ∀ t : I,
    S.b (S.run a k t x) w ≤ max (dist (S.p x) (S.p w))
      ((1-t.val)*S.b x w + t.val*(S.b a w + err k)) ∧
    S.c (S.run a k t x) w ≤ (1-t.val)*S.c x w + t.val*(S.c a w + err k)

/- A finite penalty for distancing a triple from finite subsets of an old
stage. The estimate for all such penalties lets us pass to completions
without assuming compactness of the earlier stages. -/
private def Scene.test (S : Scene) (a : N) (F : ℕ → Set N) (v : ℕ → ℝ)
    (n : ℕ) (x : N) := ∑ i ∈ Finset.range n, v i * S.rad a (F i) x

private def Tests (S : Scene) (a : N) (F : ℕ → Set N) :=
  ∀ i, (F i).Finite ∧ (F i).Nonempty ∧ F i ⊆ S.age a

private def Scene.loss (S : Scene) (pair : Bool) (x y z : N) :=
  if pair then S.c x y else S.gap x y z

private structure Reflects (S : Scene) : Prop where
  hit : ∀ a ∈ S.U, ∀ x ∈ S.age a, S.rad a {x} x ≤ 0
  near : ∀ a ∈ S.U, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ S.age a →
    ∀ x ∈ S.age a, ∃ y ∈ F, S.d x y ≤ S.rad a F x
  pos : ∀ a ∈ S.U, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ S.age a →
    ∀ x ∈ S.U, 0 ≤ S.rad a F x
  lip : ∀ a ∈ S.U, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ S.age a →
    ∀ x ∈ S.U, ∀ y ∈ S.U, S.rad a F x ≤ S.rad a F y + S.d x y
  tight : ∀ a ∈ S.U, ∀ x ∈ S.U, ∀ ε : ℝ, 0 < ε →
    ∃ F : Set N, F.Finite ∧ F.Nonempty ∧ F ⊆ S.age a ∧ S.rad a F x < ε
  mono : ∀ a ∈ S.U, ∀ F G : Set N, G.Finite → F.Nonempty → F ⊆ G → G ⊆ S.age a →
    ∀ x ∈ S.U, S.rad a G x ≤ S.rad a F x
  descend : ∀ a ∈ S.U, ∀ F G H, Tests S a F → Tests S a G → Tests S a H →
    ∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i) → ∀ n, ∀ r : ℝ, 0 ≤ r → ∀ flag : Bool,
    ∀ x ∈ S.U, ∀ y ∈ S.U, ∀ z ∈ S.U, ∀ ε : ℝ, 0 < ε →
    ∃ u ∈ S.age a, ∃ w ∈ S.age a, ∃ t ∈ S.age a,
      r*S.loss flag u w t + S.test a F v n u + S.test a G v n w + S.test a H v n t <
      r*S.loss flag x y z + S.test a F v n x + S.test a G v n y + S.test a H v n z + ε

private structure Good (S : Scene) : Prop where
  sound : Sound S
  ages : Ages S
  lines : Lines S
  cones : Cones S
  refl : Reflects S


variable {S T W : Scene} {a b x y z : N}

private lemma Sound.sd (h : Sound S) : Semi S.U S.d where
  self x hx := add_eq_zero_iff_of_nonneg
    (h.sb.nonneg hx hx) (h.sc.nonneg hx hx) |>.mpr ⟨h.sb.self _ hx,h.sc.self _ hx⟩
  flip x hx y hy := by unfold Scene.d; rw [h.sb.flip _ hx _ hy,h.sc.flip _ hx _ hy]
  tri x hx y hy z hz := by
    unfold Scene.d
    linarith [h.sb.tri _ hx _ hy _ hz,h.sc.tri _ hx _ hy _ hz]

private lemma Sound.cle (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) :
    S.c x y ≤ S.d x y := le_add_of_nonneg_left (h.sb.nonneg hx hy)

private lemma Sound.ble (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) :
    S.b x y ≤ S.d x y := le_add_of_nonneg_right (h.sc.nonneg hx hy)

private lemma Sound.cmax (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) :
    S.c x y ≤ 4 := by
  linarith [h.sc.tri _ hx _ (h.base root) _ hy, h.sc.flip _ hy _ (h.base root),
    h.cap _ hx,h.cap _ hy]

private lemma Sound.eq (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) (he : S.d x y = 0) :
    x = y := h.sep _ hx _ hy (le_antisymm ((h.cle hx hy).trans_eq he) (h.sc.nonneg hx hy))

private lemma Sound.cpos (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) (hn : x ≠ y) :
    0 < S.c x y := lt_of_le_of_ne (h.sc.nonneg hx hy) fun he => hn (h.sep _ hx _ hy he.symm)

private lemma Sound.gap (h : Sound S) (hx : x ∈ S.U) (hy : y ∈ S.U) (hz : z ∈ S.U) :
    0 ≤ S.gap x y z := sub_nonneg.mpr (h.sc.tri _ hx _ hy _ hz)

private abbrev space (h : Sound S) : MetricSpace S.U where
  dist x y := S.d x y
  dist_self x := h.sd.self _ x.property
  dist_comm x y := h.sd.flip _ x.property _ y.property
  dist_triangle x y z := h.sd.tri _ x.property _ y.property _ z.property
  eq_of_dist_eq_zero {x y} e := Subtype.ext (h.eq x.property y.property e)

private lemma Ages.lt (h : Ages S) (ha : a ∈ S.U) (hb : b ∈ S.U) :
    S.old a b ↔ S.age a ⊂ S.age b := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h.down _ hb _ h₁, fun k => h₂ (k (h.mem _ hb))⟩
  intro he
  exact ⟨he.1 (h.mem _ ha), fun k => he.2 (h.down _ ha _ k)⟩

private lemma Ages.ge (h : Ages S) (ha : a ∈ S.U) (hb : b ∈ S.U)
    (he : ¬ S.old a b) : b ∈ S.age a := by
  by_contra hn
  exact he ⟨(h.total _ ha _ hb).resolve_right hn,hn⟩

private lemma Ages.join (h : Ages S) (ha : a ∈ S.U) (hb : b ∈ S.U) :
    ∃ z ∈ S.U, a ∈ S.age z ∧ b ∈ S.age z := by
  rcases h.total _ ha _ hb with k|k
  · exact ⟨b,hb,k,h.mem _ hb⟩
  exact ⟨a,ha,h.mem _ ha,k⟩

private lemma Good.left (h : Good S) (e : S.bar a b) : a ∈ S.U :=
  h.ages.sub _ e (h.lines.born a b e).2.1.1
private lemma Good.right (h : Good S) (e : S.bar a b) : b ∈ S.U :=
  h.ages.sub _ e (h.lines.born a b e).2.2.1

private lemma Good.mem_edge (h : Good S) (e : S.bar a b) (t : I) : edge a b t ∈ S.U := by
  rcases endpoints t with rfl|rfl|ht
  · rw [edge_zero]; exact h.left e
  · rw [edge_one]; exact h.right e
  rw [edge_open _ _ ht]; exact (h.lines.whole _ _ e _ ht).1

private lemma Good.online_mem (h : Good S) (hx : S.online a b x) : x ∈ S.U := by
  obtain ⟨h₁,t,rfl⟩ := hx
  exact h.mem_edge h₁ t

private lemma Good.edge_inj (h : Good S) (e : S.bar a b) : Function.Injective (edge a b) := by
  intro i j he
  have hp := h.sound.cpos (h.left e) (h.right e) (h.lines.born _ _ e).1
  have hh := (h.lines.speed _ _ e i j).2
  rw [he,h.sound.sc.self _ (h.mem_edge e j)] at hh
  exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hp.ne')

private lemma udist_zero (i : I) : dist i 0 = i.val := by
  rw [Subtype.dist_eq,Real.dist_eq,show (0:I).val=0 from rfl,sub_zero,abs_of_nonneg i.property.1]

private lemma udist_one (i : I) : dist i 1 = 1-i.val := by
  rw [dist_comm,Subtype.dist_eq,Real.dist_eq,show (1:I).val=1 from rfl,
      abs_of_nonneg (sub_nonneg.mpr i.property.2)]

private lemma Good.dspeed (h : Good S) (e : S.bar a b) (i j : I) :
    S.d (edge a b i) (edge a b j) = S.d a b * dist i j := by
  obtain ⟨hb,hc⟩ := h.lines.speed _ _ e i j
  unfold Scene.d; rw [hb,hc,add_mul]

private lemma Good.seg (h : Good S) (e : S.bar a b) (s t : I) :
    let _ := space h.sound
    ∃ f : Path (⟨edge a b s,h.mem_edge e s⟩ : S.U) ⟨edge a b t,h.mem_edge e t⟩, IsGeodesic f := by
  let _ := space h.sound
  let f : I → S.U := fun i => ⟨edge a b (Tiling.blend i s t),h.mem_edge e _⟩
  let X : S.U := ⟨edge a b s,h.mem_edge e _⟩
  let Y : S.U := ⟨edge a b t,h.mem_edge e _⟩
  have hd (i j) : dist (f i) (f j) = dist X Y * dist i j := by
    change S.d (edge _ _ _) (edge _ _ _) = S.d (edge _ _ _) (edge _ _ _) * _
    rw [h.dspeed e,h.dspeed e,mul_assoc]
    congr 1
    simp only [Subtype.dist_eq,Real.dist_eq,Tiling.blend]
    rw [← abs_mul, ← abs_neg ((s.val-t.val)*(i.val-j.val))]
    congr 1
    ring
  have hl : LipschitzWith (nndist X Y) f := LipschitzWith.of_dist_le_mul
    fun i j => (hd i j).le
  exact ⟨⟨⟨f,hl.continuous⟩,Subtype.ext (congrArg (edge a b) (Tiling.blend_zero s t)),
    Subtype.ext (congrArg (edge a b) (Tiling.blend_one s t))⟩,hd⟩

private lemma Good.unique (h : Good S) (fill : ∀ x ∈ S.U, ∀ y ∈ S.U, x ≠ y → S.onPair x y) :
    let _ := space h.sound
    UniqueSegments S.U := by
  let _ := space h.sound
  change @UniqueSegments S.U (space h.sound)
  intro x y
  by_cases he : x = y
  · subst y
    refine ⟨Path.refl x,fun i j => by simp, fun g hg => Path.ext ?_⟩
    funext i
    have hi := hg i 0
    rw [g.source,dist_self,zero_mul] at hi
    exact dist_eq_zero.mp hi
  have hn : x.val ≠ y.val := fun eq => he (Subtype.ext eq)
  obtain ⟨a,b,⟨e,s,hs⟩,_,t,ht⟩ := fill _ x.property _ y.property hn
  have hx : x = ⟨_,h.mem_edge e s⟩ := Subtype.ext hs
  have hy : y = ⟨_,h.mem_edge e t⟩ := Subtype.ext ht
  have ex : ∃ f : Path x y, IsGeodesic f := by rw [hx,hy]; exact h.seg e s t
  obtain ⟨f,hf⟩ := ex
  have loc (g : Path x y) (hg : IsGeodesic g) (i : I) :
      ∃ u, (g i).val = edge a b u ∧ dist s u = dist s t * i.val ∧
        dist u t = dist s t * (1-i.val) := by
    have h₁ := hg 0 i
    have h₂ := hg i 1
    rw [g.source, dist_comm (0:I), udist_zero] at h₁
    rw [g.target, udist_one] at h₂
    have ho : S.online a b (g i).val := by
      by_cases hxi : x.val = (g i).val
      · exact ⟨e,s,hxi.symm.trans hs⟩
      by_cases hiy : (g i).val = y.val
      · exact ⟨e,t,hiy.trans ht⟩
      change S.d x.val (g i).val = S.d x.val y.val * i.val at h₁
      change S.d (g i).val y.val = S.d x.val y.val * (1-i.val) at h₂
      have hgap : S.gap x.val (g i).val y.val = 0 := by
        unfold Scene.d at h₁ h₂
        unfold Scene.gap
        linarith [h.sound.sb.tri _ x.property _ (g i).property _ y.property,
          h.sound.sc.tri _ x.property _ (g i).property _ y.property]
      obtain ⟨a',b',h₃,h₄,h₅⟩ := h.lines.straight _ x.property _ (g i).property _ y.property
        hxi hiy hgap
      obtain ⟨rfl,rfl⟩ := h.lines.distinct _ _ _ _ _ _ hn ⟨e,s,hs⟩ ⟨e,t,ht⟩ h₃ h₅
      exact h₄
    obtain ⟨_,u,hu⟩ := ho
    change S.d x.val (g i).val = S.d x.val y.val * i.val at h₁
    change S.d (g i).val y.val = S.d x.val y.val * (1-i.val) at h₂
    rw [hu,hs,ht,h.dspeed e,h.dspeed e,mul_assoc] at h₁ h₂
    have hp : S.d a b ≠ 0 := fun eq =>
      (h.lines.born _ _ e).1 (h.sound.eq (h.left e) (h.right e) eq)
    exact ⟨u,hu,mul_left_cancel₀ hp h₁,mul_left_cancel₀ hp h₂⟩
  refine ⟨f,hf,fun g hg => Path.ext ?_⟩
  funext i
  obtain ⟨u,hu,h₁,h₂⟩ := loc g hg i
  obtain ⟨v,hv,h₃,h₄⟩ := loc f hf i
  have hst : s.val ≠ t.val := fun e => hn (hs.trans
    ((congrArg _ (Subtype.ext e)).trans ht.symm))
  have h₅ := h₁.trans h₃.symm
  have h₆ := h₂.trans h₄.symm
  simp only [Subtype.dist_eq,Real.dist_eq,abs_eq_abs] at h₅ h₆
  have huv : u = v := Subtype.ext (by rcases h₅ with h₅|h₅ <;>
    rcases h₆ with h₆|h₆ <;> first | linarith | exact False.elim (hst (by linarith)))
  exact Subtype.ext (hu.trans ((congrArg _ huv).trans hv.symm))


private def Full (S : Scene) := ∀ a ∈ S.U, ∀ k, key a k ∈ S.U
private abbrev Index (S : Scene) := S.U × ℕ
private def idx (i : Index S) := key i.1.val i.2
private def later (i j : Index S) := S.age (idx j) ⊆ S.age (idx i)
private def after (i j : Index S) := S.old (idx j) (idx i)

private lemma Ages.less (h : Ages S) {x y z} (hy : y ∈ S.U) (hz : z ∈ S.U)
    (hx : x ∈ S.age y) (he : S.old y z) : S.old x z :=
  ⟨h.down _ hz _ he.1 hx,fun e => he.2 (h.down _ hy _ hx e)⟩

private lemma Good.ordered (h : Good S) (f : Full S) (s : Finset (Index S)) :
    ∃ l : List (Index S), l.Pairwise after ∧ ∀ i, i ∈ l ↔ i ∈ s := by
  classical
  have v (i : Index S) : idx i ∈ S.U := f _ i.1.property _
  let _ : IsTrans (Index S) later := ⟨fun _ _ _ h k => k.trans h⟩
  let _ : Std.Antisymm (later (S := S)) := ⟨by
    intro i j hi hj
    have e := h.cones.unique _ _ _ _ (v i) (v j) (Subset.antisymm hj hi)
    exact Prod.ext (Subtype.ext e.1) e.2⟩
  let _ : Std.Total (later (S := S)) := ⟨fun i j =>
    (h.ages.total _ (v i) _ (v j)).symm.imp (h.ages.down _ (v i) _) (h.ages.down _ (v j) _)⟩
  refine ⟨s.sort later, ?_,fun i => Finset.mem_sort _⟩
  apply ((s.pairwise_sort later).and (s.sort_nodup later)).imp
  intro i j e
  apply (h.ages.lt (v j) (v i)).mpr
  exact ⟨e.1,fun he => e.2 (antisymm e.1 he)⟩

private def gather (S : Scene) (z : B) (u : Index S → I) : List (Index S) → N
  | [] => .start z
  | i::l => S.run i.1.val i.2 (u i) (gather S z u l)

private lemma Good.gathering (h : Good S) (f : Full S) (z : B) (u : Index S → I)
    {l : List (Index S)} (hl : l.Pairwise after) :
    gather S z u l ∈ S.U ∧ S.p (gather S z u l) = z ∧
      ∀ i : Index S, (∀ j ∈ l, after i j) → S.old (gather S z u l) (idx i) := by
  have v (i : Index S) : idx i ∈ S.U := f _ i.1.property _
  induction l with
  | nil =>
    refine ⟨h.sound.base _,h.sound.retract _,fun i _ => ?_⟩
    exact h.ages.less i.1.property (v i) (h.ages.first _ i.1.property _)
      (h.cones.anchor _ _ (v i))
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨ha,he,hg⟩ := ih hl
    obtain ⟨hb,hb'⟩ := h.cones.act _ _ (v i) _ ha (hg i hi) (u i)
    exact ⟨h.ages.sub _ (v i) hb,hb'.trans he,fun j hj =>
      h.ages.less (v i) (v j) hb (hj i (List.mem_cons_self ..))⟩

private lemma Good.gather_cont (h : Good S) (f : Full S) {Z : Type} [TopologicalSpace Z]
    {z : Z → B} (hz : Continuous z) {u : Index S → Z → I} (hu : ∀ i, Continuous (u i))
    {l : List (Index S)} (hl : l.Pairwise after) :
    letI := space h.sound
    Continuous (fun w : Z => (⟨gather S (z w) (fun i => u i w) l,
      (h.gathering f _ _ hl).1⟩ : S.U)) := by
  let _ := space h.sound
  have v (i : Index S) : idx i ∈ S.U := f _ i.1.property _
  induction l with
  | nil =>
    let j : B → S.U := fun b => ⟨.start b,h.sound.base _⟩
    have hj : LipschitzWith 2 j := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      change S.b (.start a) (.start b) + S.c (.start a) (.start b) ≤ (↑(2:ℝ≥0):ℝ) * dist a b
      rw [h.sound.initb,h.sound.initc]
      norm_num
      linarith [div_le_self (dist_nonneg (x := a) (y := b))
        (show 1 ≤ 1+dist a b by simp)]
    exact hj.continuous.comp hz
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.pairwise_cons.mp hl
    let g : Z → S.U := fun w => ⟨gather S (z w) (fun i => u i w) l,
      (h.gathering f _ _ hl').1⟩
    have hg : Continuous g := ih hl'
    have ho (w : Z) : S.old (g w) (idx i) := (h.gathering f _ _ hl').2.2 i hi
    apply continuous_iff_continuousAt.mpr
    intro w
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hp : 0 < ε/40 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp (hg.tendsto w) _ hp,
      Metric.tendsto_nhds.mp ((hu i).tendsto w) _ hp] with w' hw' he'
    apply lt_of_le_of_lt (h.cones.lip _ _ (v i) _ (g w').property (ho w')
      _ (g w).property (ho w) (u i w') (u i w))
    change dist (g w') (g w) < ε/40 at hw'
    change 20*(dist (u i w') (u i w)+dist (g w') (g w)) < ε
    linarith

private lemma gather_zero (S : Scene) (z : B) (u : Index S → I) (l : List (Index S)) :
    gather S z u (l.filter fun i => decide (u i ≠ 0)) = gather S z u l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [ne_eq, decide_not] at ih
    by_cases he : u i = 0
    · simp [List.filter,he,gather,Scene.run,ih]
    · simp [List.filter,he,gather,ih]

private lemma after_irrefl (S : Scene) : Std.Irrefl (after (S := S)) :=
  ⟨fun _ h => h.2 h.1⟩

private lemma after_asymm (S : Scene) :
    Std.Antisymm (after (S := S)) := ⟨fun _ _ he e => False.elim (he.2 e.1)⟩


private lemma Ages.earliest (h : Ages S) {l : List (Index S)} (hl : l ≠ []) :
    ∃ i ∈ l, ∀ j ∈ l, i.1.val ∈ S.age j.1.val := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases he : l = []
    · subst l; exact ⟨a,by simp,by simpa using h.mem _ a.1.property⟩
    obtain ⟨i,hi,hh⟩ := ih he
    rcases h.total _ a.1.property _ i.1.property with h₁|h₁
    · refine ⟨a,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h.mem _ j.1.property
      exact h.down _ j.1.property _ (hh j hj) h₁
    refine ⟨i,List.mem_cons_of_mem _ hi,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact h₁
    exact hh _ hj

private lemma Good.gather_bound (h : Good S) (f : Full S) (z : B) (u : Index S → I)
    (w : S.U) (R : ℝ) (hz : dist z (S.p w) ≤ R)
    {l : List (Index S)} (hl : l.Pairwise after)
    (hw : ∀ i ∈ l, w.val ∈ S.age i.1.val ∧ S.d i.1 w + err i.2 ≤ R)
    (hs : ∃ i ∈ l, u i = 1) :
    S.b (gather S z u l) w ≤ R ∧ S.c (gather S z u l) w ≤ R := by
  induction l with
  | nil => simp at hs
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.pairwise_cons.mp hl
    obtain ⟨hiw,hd⟩ := hw i (List.mem_cons_self ..)
    have hk := f _ i.1.property i.2
    obtain ⟨ha,he,hg⟩ := h.gathering f z u hl'
    obtain ⟨hb,hc⟩ := h.cones.bound _ _ hk _ ha (hg i hi) _ w.property
      (h.ages.less i.1.property hk hiw (h.cones.anchor _ _ hk)) (u i)
    rw [he] at hb
    have h₁ := add_le_add_left (h.sound.ble i.1.property w.property) (err i.2)
    have h₂ := add_le_add_left (h.sound.cle i.1.property w.property) (err i.2)
    refine ⟨hb.trans (max_le hz ?_),hc.trans ?_⟩ <;>
      by_cases hu : u i = 1
    · rw [hu,show (1:I).val = 1 from rfl]; linarith
    · have ht : ∃ j ∈ l, u j = 1 := by
        obtain ⟨j,hj,hj'⟩ := hs
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (by rintro rfl; contradiction),hj'⟩
      have hle := (ih hl' (fun j hj => hw _ (List.mem_cons_of_mem _ hj)) ht).1
      linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (u i).property.2),
        mul_le_mul_of_nonneg_left (show S.b i.1 w+err i.2 ≤ R by linarith) (u i).property.1]
    · rw [hu,show (1:I).val = 1 from rfl]; linarith
    · have ht : ∃ j ∈ l, u j = 1 := by
        obtain ⟨j,hj,hj'⟩ := hs
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (by rintro rfl; contradiction),hj'⟩
      have hle := (ih hl' (fun j hj => hw _ (List.mem_cons_of_mem _ hj)) ht).2
      linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (u i).property.2),
        mul_le_mul_of_nonneg_left (show S.c i.1 w+err i.2 ≤ R by linarith) (u i).property.1]

private lemma Good.gather_near (h : Good S) (f : Full S) (z : B) (u : Index S → I)
    {l : List (Index S)} (hl : l.Pairwise after) (y : S.U)
    {R : ℝ} (hr : 0 < R) (hw : ∀ i ∈ l, S.d i.1 y < R ∧ err i.2 < R)
    (hs : ∃ i ∈ l, u i = 1) :
    S.d (gather S z u l) y ≤ 7*R + 2*dist z (S.p y) := by
  obtain ⟨i,hi,h₀⟩ := h.ages.earliest (l := l) (by rintro rfl; simp at hs)
  have e := (hw i hi).1
  have h₁ := (h.sound.pb _ i.1.property _ y.property).trans (h.sound.ble i.1.property y.property)
  have h₂ : dist z (S.p i.1) ≤ 3*R + dist z (S.p y) := by
    linarith [dist_triangle_right z (S.p i.1) (S.p y)]
  have hh (j) (hj : j ∈ l) :
      i.1.val ∈ S.age j.1.val ∧ S.d j.1 i.1 + err j.2 ≤ 3*R + dist z (S.p y) := by
    obtain ⟨h₃,h₄⟩ := hw j hj
    exact ⟨h₀ _ hj,by linarith [h.sound.sd.tri _ j.1.property _ y.property _ i.1.property,h.sound.sd.flip _ y.property _ i.1.property,dist_nonneg (x := z) (y := S.p y)]⟩
  obtain ⟨hb,hc⟩ := h.gather_bound f z u i.1 _ h₂ hl hh hs
  apply (h.sound.sd.tri _ (h.gathering f _ _ hl).1 _ i.1.property _ y.property).trans
  unfold Scene.d at *
  linarith


private lemma err_small {r : ℝ} (hr : 0 < r) : ∃ k, err k < r := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  exact ⟨k,(div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
    (by linarith [(div_lt_iff₀ hr).mp hk])⟩

/-- A lift near a prescribed (not necessarily compatible) point-valued map.
At the closed end, use just one cone. -/
private lemma Good.interpolate (h : Good S) (f : Full S) {Z : Type} [MetricSpace Z] :
    letI := space h.sound
    ∀ (y : Z → S.U) (z : Z → B) (R : Z → ℝ), Continuous y → Continuous z →
    Continuous R → (∀ w, 0 < R w) → ∀ C : Set Z, IsClosed C →
    ∀ j : Index S, (∀ w ∈ C, dist j.1 (y w) < R w ∧ err j.2 < R w) →
    ∃ g : Z → S.U, Continuous g ∧
      (∀ w, dist (g w) (y w) ≤ 7*R w + 2*dist (z w) (S.p (y w))) ∧
      ∀ w ∈ C, (g w).val = .tip j.1.val j.2 (z w) := by
  classical
  let _ := space h.sound
  intro y z R cy cz cr hr C hc j hj
  let U : Index S → Set Z := fun i =>
    {w | dist i.1 (y w) < R w ∧ err i.2 < R w} ∩ (if i = j then univ else Cᶜ)
  have ho (i) : IsOpen (U i) := by
    refine ((isOpen_lt (continuous_const.dist cy) cr).inter
      (isOpen_lt continuous_const cr)).inter ?_
    split
    · exact isOpen_univ
    exact hc.isOpen_compl
  have cov : univ ⊆ ⋃ i, U i := by
    intro w _
    apply mem_iUnion.mpr
    by_cases hw : w ∈ C
    · exact ⟨j,hj w hw,by simp⟩
    obtain ⟨k,hk⟩ := err_small (hr w)
    exact ⟨(y w,k),⟨by simpa using hr w,hk⟩,by split <;> simp [hw]⟩
  obtain ⟨b,hb⟩ := BumpCovering.exists_isSubordinate isClosed_univ U ho cov
  let u (i : Index S) (w : Z) : I := ⟨b i w,b.nonneg _ _,b.le_one _ _⟩
  have cu (i) : Continuous (u i) := (b i).continuous.subtype_mk _
  choose L hL hmem using fun w => h.ordered f (b.point_finite w).toFinset
  have mem (w i) : i ∈ L w ↔ u i w ≠ 0 := by
    rw [hmem,Set.Finite.mem_toFinset]
    exact not_congr (show b i w = 0 ↔ u i w = 0 from
      ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩)
  have sup (w i) (hi : i ∈ L w) : w ∈ U i :=
    hb i (subset_closure (show w ∈ Function.support (b i) from
      ((Set.Finite.mem_toFinset (b.point_finite w)).mp ((hmem w i).mp hi))))
  have one (w) : ∃ i ∈ L w, u i w = 1 := by
    obtain ⟨i,hi⟩ := b.eventuallyEq_one' w trivial
    have he : u i w = 1 := Subtype.ext hi.self_of_nhds
    exact ⟨i,(mem _ _).mpr (he ▸ one_ne_zero),he⟩
  let g : Z → S.U := fun w => ⟨gather S (z w) (fun i => u i w) (L w),
    (h.gathering f _ _ (hL w)).1⟩
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro w
    obtain ⟨F,hF⟩ := b.locallyFinite.exists_finset_support w
    obtain ⟨l,hl,hm⟩ := h.ordered f F
    apply (h.gather_cont f cz cu hl).continuousAt.congr_of_eventuallyEq
    filter_upwards [hF] with p hp
    let _ := after_irrefl S
    let _ := after_asymm S
    have he : L p = l.filter (fun i => decide (u i p ≠ 0)) := by
      apply (hL p).eq_of_mem_iff (hl.filter _)
      intro i
      rw [List.mem_filter,decide_eq_true_eq,hm,← mem]
      exact ⟨fun hi => ⟨hp ((Set.Finite.mem_toFinset (b.point_finite p)).mp ((hmem _ _).mp hi)),hi⟩,And.right⟩
    apply Subtype.ext
    exact (congrArg (gather S (z p) (fun i => u i p)) he).trans (gather_zero ..)
  · intro w
    exact h.gather_near f _ _ (hL w) (y w) (hr w) (fun i hi => (sup w i hi).1) (one w)
  intro w hw
  have only (i) (hi : i ∈ L w) : i = j := by
    by_contra hn
    have ht := (sup w i hi).2
    rw [if_neg hn] at ht
    exact ht hw
  obtain ⟨i,hi,he⟩ := one w
  obtain rfl := only i hi
  have hl : L w = [i] := by
    let _ := after_irrefl S
    let _ := after_asymm S
    apply (hL w).eq_of_mem_iff (List.pairwise_singleton ..)
    intro k
    rw [List.mem_singleton]
    exact ⟨only _,by rintro rfl; exact hi⟩
  change gather _ _ _ _ = _
  rw [hl,gather,gather]
  simp [Scene.run,he,h.sound.retract]


private lemma Good.contract (h : Good S) (f : Full S) :
    @LocallyContractibleSpace S.U (space h.sound).toUniformSpace.toTopologicalSpace := by
  classical
  let _ := space h.sound
  let p : S.U → B := fun x => S.p x
  have hp : LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul]
    exact (h.sound.pb _ a.property _ b.property).trans (h.sound.ble a.property b.property)
  intro a U hu
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let r := ε/20
  have hr : 0 < r := by unfold r; positivity
  let D := ball (p a) r
  obtain ⟨W,hW,hw,z,⟨H⟩⟩ := Tiling.contract (p a) D (ball_mem_nhds _ hr)
  let V := ball a r ∩ p ⁻¹' W
  have hv : V ∈ 𝓝 a := inter_mem (ball_mem_nhds a hr)
    (hp.continuous.continuousAt.preimage_mem_nhds hw)
  have hvu : V ⊆ U := fun _ hx => hsub ((ball_subset_ball (by unfold r; linarith : r ≤ ε)) hx.1)
  let y : I × V → S.U := fun v => v.2.val
  let Z : I × V → B := fun v => (H (v.1,⟨p (y v),v.2.property.2⟩)).val
  let R : I × V → ℝ := fun v => r*v.1.val
  have cy : Continuous y := continuous_subtype_val.comp continuous_snd
  have cz : Continuous Z := continuous_subtype_val.comp
    (H.continuous.comp (continuous_fst.prodMk ((hp.continuous.comp cy).subtype_mk _)))
  have cr : Continuous R := continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  let J := {v : I × V | 0 < R v}
  have jopen : IsOpen J := isOpen_lt continuous_const cr
  obtain ⟨k,hk⟩ := err_small hr
  let i : Index S := (a,k)
  let C := {v : J | v.val.1 = 1}
  have hc : IsClosed C := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hs (v : J) (hv : v ∈ C) : dist i.1 (y v) < R v ∧ err i.2 < R v := by
    change v.val.1 = 1 at hv
    have he' : R v = r := by unfold R; rw [hv]; simp
    rw [he',dist_comm]
    exact ⟨v.val.2.property.1,hk⟩
  obtain ⟨g,cg,eg,fg⟩ := h.interpolate f (y ∘ Subtype.val) (Z ∘ Subtype.val)
    (R ∘ Subtype.val) (cy.comp continuous_subtype_val) (cz.comp continuous_subtype_val)
    (cr.comp continuous_subtype_val) (fun v : J => v.property) C hc i hs
  let G (v : I × V) : S.U := if e : v ∈ J then g ⟨v,e⟩ else y v
  let A (v : I × V) := 7*R v + 2*dist (Z v) (p (y v))
  have ca : Continuous A := (continuous_const.mul cr).add
    (continuous_const.mul (cz.dist (hp.continuous.comp cy)))
  have hd (v : I × V) : dist (G v) (y v) ≤ A v := by
    unfold G
    split
    · rename_i e; exact eg ⟨v,e⟩
    rw [dist_self]
    have hR := mul_nonneg hr.le v.1.property.1
    unfold A R
    linarith [dist_nonneg (x := Z v) (y := p (y v))]
  have g0 (b : V) : G (0,b) = b.val := by simp [G,J,R,y]
  have g1 (b : V) : (G (1,b)).val = .tip a.val k z.val := by
    have h₁ : ((1:I),b) ∈ J := by simpa [J,R] using hr
    rw [show G (1,b) = g ⟨(1,b),h₁⟩ from dif_pos h₁,fg _ (show (⟨(1,b),h₁⟩ : J) ∈ C from rfl)]
    exact congrArg (N.tip a.val k) (congrArg Subtype.val
      (H.apply_one ⟨p b.val,b.property.2⟩))
  have cG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨t,b⟩
    by_cases ht : t = 0
    · subst t
      have hz : Z (0,b) = p (y (0,b)) :=
        congrArg Subtype.val (H.apply_zero ⟨p b.val,b.property.2⟩)
      have ha : A (0,b) = 0 := by unfold A; rw [hz,dist_self]; simp [R]
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      have he' : A (0,b) < δ/2 := by linarith
      filter_upwards [(ca.tendsto _).eventually (gt_mem_nhds he'),
        Metric.tendsto_nhds.mp (cy.tendsto (0,b)) _ (half_pos hδ)] with w hw hw'
      change A w < δ/2 at hw
      rw [g0]
      change dist (y w) b.val < δ/2 at hw'
      linarith [hd w,dist_triangle (G w) (y w) b.val]
    have hj : (t,b) ∈ J := mul_pos hr (lt_of_le_of_ne t.property.1
      (fun e => ht (Subtype.ext e.symm)))
    have ce : ContinuousOn G J := continuousOn_iff_continuous_domRestrict.mpr
      (cg.congr fun w => (show G w.val = g w from dif_pos w.property).symm)
    exact ce.continuousAt (jopen.mem_nhds hj)
  have gu (v) : G v ∈ U := by
    apply hsub
    have h₁ : dist (y v) a < r := v.2.property.1
    have h₂ : dist (Z v) (p a) < r := (H (v.1,⟨_,v.2.property.2⟩)).property
    have h₃ : dist (p (y v)) (p a) < r := mem_ball.mp (hW v.2.property.2)
    have hh := hd v
    have h₄ : R v ≤ r := mul_le_of_le_one_right hr.le v.1.property.2
    unfold A at hh
    rw [mem_ball]
    linarith [dist_triangle_right (Z v) (p (y v)) (p a),dist_triangle (G v) (y v) a,
      show r = ε/20 from rfl]
  let b₀ : V := ⟨a,mem_of_mem_nhds hv⟩
  refine ⟨V,hvu,hv,⟨_,gu (1,b₀)⟩,⟨⟨⟨fun v => ⟨G v,gu v⟩,cG.subtype_mk _⟩,
    fun b => Subtype.ext (g0 b),fun b => Subtype.ext (Subtype.ext ?_)⟩⟩⟩
  exact (g1 b).trans (g1 b₀).symm


private lemma Good.finish (h : Good S) (f : Full S)
    (fill : ∀ x ∈ S.U, ∀ y ∈ S.U, x ≠ y → S.onPair x y)
    (hd : Done S S.U) : type_of% @OMA.S_mo_429553.main := by
  let _ := space h.sound
  have cp : CompleteSpace S.U := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    obtain ⟨x,hx,he⟩ := hd (fun n => (u n).val) (fun n => (u n).property)
      (Metric.cauchySeq_iff.mp hu)
    exact ⟨⟨x,hx⟩,tendsto_iff_dist_tendsto_zero.mpr he⟩
  let q : S.U → B := fun x => S.p x
  let j : B → S.U := fun b => ⟨.start b,h.sound.base _⟩
  have hq (x y : S.U) : dist (q x) (q y) ≤ dist x y :=
    (h.sound.pb _ x.property _ y.property).trans (h.sound.ble x.property y.property)
  have hj (a b) : dist (j a) (j b) ≤ 2*dist a b := by
    change S.b (.start a) (.start b) + S.c (.start a) (.start b) ≤ _
    rw [h.sound.initb,h.sound.initc]
    linarith [div_le_self (dist_nonneg (x := a) (y := b))
      (show 1 ≤ 1+dist a b by simp)]
  apply (Tiling.motion.pull q hq).loops_suffice (h.unique fill) _ (h.contract f)
    (Tiling.motion.loops_pull Tiling.loops hq h.sound.retract hj)
  refine ⟨6,by norm_num,fun x y => ?_⟩
  change S.b x y + S.c x y < 6
  linarith [h.sound.small _ x.property _ y.property,h.sound.cmax x.property y.property]

/-- A later structure agrees with the earlier one on all its data. -/
private structure Ext (S T : Scene) : Prop where
  sub : S.U ⊆ T.U
  age : ∀ x ∈ S.U, T.age x = S.age x
  p : ∀ x ∈ S.U, T.p x = S.p x
  b : ∀ x ∈ S.U, ∀ y ∈ S.U, T.b x y = S.b x y
  c : ∀ x ∈ S.U, ∀ y ∈ S.U, T.c x y = S.c x y
  rad : ∀ a ∈ S.U, ∀ F, ∀ x ∈ S.U, T.rad a F x = S.rad a F x

private lemma Ext.refl (S : Scene) : Ext S S :=
  ⟨subset_rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
private lemma Ext.trans (e : Ext S T) (f : Ext T W) : Ext S W :=
  ⟨e.sub.trans f.sub,fun _ h => (f.age _ (e.sub h)).trans (e.age _ h),
    fun _ h => (f.p _ (e.sub h)).trans (e.p _ h),
    fun _ h _ k => (f.b _ (e.sub h) _ (e.sub k)).trans (e.b _ h _ k),
    fun _ h _ k => (f.c _ (e.sub h) _ (e.sub k)).trans (e.c _ h _ k),
    fun _ h _ _ k => (f.rad _ (e.sub h) _ _ (e.sub k)).trans (e.rad _ h _ _ k)⟩

private lemma Ext.d (e : Ext S T) (hx : x ∈ S.U) (hy : y ∈ S.U) :
    T.d x y = S.d x y := by unfold Scene.d; rw [e.b _ hx _ hy,e.c _ hx _ hy]

private lemma Ext.gap (e : Ext S T) (hx : x ∈ S.U) (hy : y ∈ S.U) (hz : z ∈ S.U) :
    T.gap x y z = S.gap x y z := by
  unfold Scene.gap; rw [e.c _ hx _ hy,e.c _ hy _ hz,e.c _ hx _ hz]

private lemma Ext.loss (e : Ext S T) (hx : x ∈ S.U) (hy : y ∈ S.U) (hz : z ∈ S.U)
    (flag : Bool) : T.loss flag x y z = S.loss flag x y z := by
  unfold Scene.loss; rw [e.c _ hx _ hy,e.gap hx hy hz]

private lemma Ext.test (e : Ext S T) (ha : a ∈ S.U) (hx : x ∈ S.U) (F v n) :
    T.test a F v n x = S.test a F v n x := by
  unfold Scene.test
  exact Finset.sum_congr rfl fun i _ => by rw [e.rad _ ha _ _ hx]

private lemma Ext.done (e : Ext S T) {A} (ha : A ⊆ S.U) (hd : Done S A) : Done T A := by
  intro u hu hc
  obtain ⟨x,hx,h⟩ := hd u hu (by
    intro ε hε
    obtain ⟨k,hk⟩ := hc ε hε
    exact ⟨k,fun i hi j hj => (e.d (ha (hu i)) (ha (hu j))).symm.trans_lt (hk i hi j hj)⟩)
  exact ⟨x,hx,h.congr (fun i => (e.d (ha (hu i)) (ha hx)).symm)⟩

private lemma Ext.old (e : Ext S T) (h : Ages S) (hy : y ∈ S.U) :
    T.old x y ↔ S.old x y := by
  unfold Scene.old
  rw [e.age _ hy]
  by_cases hx : x ∈ S.age y
  · rw [e.age _ (h.sub _ hy hx)]
  simp [hx]

private lemma Ext.align (e : Ext S T) (h : S.aligned x y z) : T.aligned x y z := by
  obtain ⟨a,b,⟨hh,hx⟩,⟨_,hy⟩,_,hz⟩ := h
  exact ⟨a,b,⟨e.sub hh,hx⟩,⟨e.sub hh,hy⟩,e.sub hh,hz⟩

private lemma Ext.run (e : Ext S T) (a k t) (hx : x ∈ S.U) :
    T.run a k t x = S.run a k t x := by simp only [Scene.run,e.p x hx]

private def Local (T : Scene) := ∀ x y z w : N, x ∈ T.U → y ∈ T.U → z ∈ T.U → w ∈ T.U →
  ∃ S : Scene, Good S ∧ Ext S T ∧ x ∈ S.U ∧ y ∈ S.U ∧ z ∈ S.U ∧ w ∈ S.U

private lemma Local.sound (l : Local T) (hne : T.U.Nonempty) : Sound T := by
  obtain ⟨o,ho⟩ := hne
  obtain ⟨A,ha,e,_⟩ := l _ _ _ _ ho ho ho ho
  have base := ha.sound.base
  constructor
  · constructor
    · intro x hx
      obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
      exact (g.b _ hx' _ hx').trans (h.sound.sb.self _ hx')
    · intro x hx y hy
      obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
      rw [g.b _ hx' _ hy',g.b _ hy' _ hx',h.sound.sb.flip _ hx' _ hy']
    intro x hx y hy z hz
    obtain ⟨S,h,g,hx',hy',hz',_⟩ := l _ _ _ _ hx hy hz hz
    rw [g.b _ hx' _ hy',g.b _ hy' _ hz',g.b _ hx' _ hz']
    exact h.sound.sb.tri _ hx' _ hy' _ hz'
  · constructor
    · intro x hx
      obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
      exact (g.c _ hx' _ hx').trans (h.sound.sc.self _ hx')
    · intro x hx y hy
      obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
      rw [g.c _ hx' _ hy',g.c _ hy' _ hx',h.sound.sc.flip _ hx' _ hy']
    intro x hx y hy z hz
    obtain ⟨S,h,g,hx',hy',hz',_⟩ := l _ _ _ _ hx hy hz hz
    rw [g.c _ hx' _ hy',g.c _ hy' _ hz',g.c _ hx' _ hz']
    exact h.sound.sc.tri _ hx' _ hy' _ hz'
  · intro x hx y hy
    obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
    rw [g.p _ hx',g.p _ hy',g.b _ hx' _ hy']
    exact h.sound.pb _ hx' _ hy'
  · intro x hx y hy he
    obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
    exact h.sound.sep _ hx' _ hy' ((g.c _ hx' _ hy').symm.trans he)
  · intro x hx y hy
    obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
    exact (g.b _ hx' _ hy').trans_le (h.sound.small _ hx' _ hy')
  · intro x hx
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    exact (g.c _ hx' _ (h.sound.base _)).trans_le (h.sound.cap _ hx')
  · exact fun x => e.sub (base x)
  · exact fun x => (e.p _ (base _)).trans (ha.sound.retract x)
  · exact fun x y => (e.b _ (base _) _ (base _)).trans (ha.sound.initb _ _)
  exact fun x y => (e.c _ (base _) _ (base _)).trans (ha.sound.initc _ _)


private lemma Local.ages (l : Local T) : Ages T := by
  constructor
  · intro x hx z
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    rw [g.age _ hx']; exact h.ages.first _ hx' z
  · intro x hx
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    rw [g.age _ hx']; exact h.ages.mem _ hx'
  · intro x hx
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    rw [g.age _ hx']; exact (h.ages.sub _ hx').trans g.sub
  · intro x hx y hy
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    rw [g.age _ hx'] at hy ⊢
    rw [g.age _ (h.ages.sub _ hx' hy)]; exact h.ages.down _ hx' _ hy
  · intro x hx y hy
    obtain ⟨S,h,g,hx',hy',_⟩ := l _ _ _ _ hx hy hx hy
    rw [g.age _ hx',g.age _ hy']; exact h.ages.total _ hx' _ hy'
  · intro x hx
    obtain ⟨S,h,g,hx',_⟩ := l _ _ _ _ hx hx hx hx
    rw [g.age _ hx']; exact g.done (h.ages.sub _ hx') (h.ages.done _ hx')
  intro u hu n
  obtain ⟨S,h,g,hu',_⟩ := l _ _ _ _ hu hu hu hu
  rw [g.age _ hu']; exact h.ages.lim u hu' n

private lemma Local.lines (l : Local T) : Lines T := by
  constructor
  · intro a b t ht
    obtain ⟨S,h,g,h₁,_⟩ := l _ _ _ _ ht ht ht ht
    exact ⟨(h.lines.edge _ _ _ h₁).1,g.sub (h.lines.edge _ _ _ h₁).2⟩
  · intro a b he
    obtain ⟨S,h,g,h₁,_⟩ := l _ _ _ _ he he he he
    rw [g.old h.ages h₁,g.old h.ages h₁]
    exact h.lines.born _ _ h₁
  · intro a b he t ht
    obtain ⟨S,h,g,h₁,_⟩ := l _ _ _ _ he he he he
    obtain ⟨ht',ha⟩ := h.lines.whole _ _ h₁ t ht
    exact ⟨g.sub ht',(g.age _ ht').trans (ha.trans (g.age _ h₁).symm)⟩
  · intro a b he i j
    obtain ⟨S,h,g,h₁,_⟩ := l _ _ _ _ he he he he
    have hi := h.mem_edge h₁ i
    have hj := h.mem_edge h₁ j
    rw [g.b _ hi _ hj,g.c _ hi _ hj,g.b _ (h.left h₁) _ (h.right h₁),
      g.c _ (h.left h₁) _ (h.right h₁)]
    exact h.lines.speed _ _ h₁ i j
  · intro a b he t ht w hw ho
    obtain ⟨S,h,g,h₁,h₂,_⟩ := l _ _ _ _ he hw he hw
    rw [g.c _ (h.mem_edge h₁ t) _ h₂,g.c _ (h.left h₁) _ (h.right h₁)]
    exact h.lines.apart _ _ h₁ t ht w h₂ ((g.old h.ages h₁).mp ho)
  · intro a b c d x y hn h₁ h₂ h₃ h₄
    obtain ⟨S,h,g,he,hf,_⟩ := l _ _ _ _ h₁.1 h₃.1 h₁.1 h₃.1
    exact h.lines.distinct _ _ _ _ x y hn ⟨he,h₁.2⟩ ⟨he,h₂.2⟩ ⟨hf,h₃.2⟩ ⟨hf,h₄.2⟩
  intro x hx y hy z hz hn hm he
  obtain ⟨S,h,g,i,j,k,_⟩ := l _ _ _ _ hx hy hz hz
  exact g.align (h.lines.straight _ i _ j _ k hn hm ((g.gap i j k).symm.trans he))

private lemma Local.cones (l : Local T) : Cones T := by
  constructor
  · intro a k z hz
    obtain ⟨S,h,g,i,_⟩ := l _ _ _ _ hz hz hz hz
    exact g.sub (h.cones.tips _ _ _ i)
  · intro a k x t hx
    obtain ⟨S,h,g,i,_⟩ := l _ _ _ _ hx hx hx hx
    exact g.sub (h.cones.sides _ _ _ _ i)
  · intro a k he
    obtain ⟨S,h,g,i,_⟩ := l _ _ _ _ he he he he
    exact (g.old h.ages i).mpr (h.cones.anchor _ _ i)
  · intro a k b m he hf hh
    obtain ⟨S,h,g,i,j,_⟩ := l _ _ _ _ he hf he hf
    rw [g.age _ i,g.age _ j] at hh
    exact h.cones.unique _ _ _ _ i j hh
  · intro a k he x hx ox t
    obtain ⟨S,h,g,i,j,_⟩ := l _ _ _ _ he hx he hx
    obtain ⟨hu,hp⟩ := h.cones.act _ _ i _ j ((g.old h.ages i).mp ox) t
    rw [g.run _ _ _ j,g.age _ i,g.p _ j,g.p _ (h.ages.sub _ i hu)]
    exact ⟨hu,hp⟩
  · intro a k he x hx ox y hy oy t u
    obtain ⟨S,h,g,i,j,m,_⟩ := l _ _ _ _ he hx hy hy
    rw [g.old h.ages i] at ox oy
    have ht := h.ages.sub _ i (h.cones.act _ _ i _ j ox t).1
    have hu := h.ages.sub _ i (h.cones.act _ _ i _ m oy u).1
    rw [g.run _ _ _ j,g.run _ _ _ m,g.d ht hu,g.d j m]
    exact h.cones.lip _ _ i _ j ox _ m oy t u
  intro a k he x hx ox w hw ow t
  obtain ⟨S,h,g,i,j,m,_⟩ := l _ _ _ _ he hx hw hw
  rw [g.old h.ages i] at ox ow
  have ht := h.ages.sub _ i (h.cones.act _ _ i _ j ox t).1
  have ha := h.ages.sub _ i (h.cones.anchor _ _ i).1
  rw [g.run _ _ _ j,g.p _ j,g.p _ m,g.b _ ht _ m,g.c _ ht _ m,
    g.b _ j _ m,g.c _ j _ m,g.b _ ha _ m,g.c _ ha _ m]
  exact h.cones.bound _ _ i _ j ox _ m ow t

private lemma Local.reflects (l : Local T) : Reflects T := by
  constructor
  · intro a ha x hx
    obtain ⟨S,h,g,i,_⟩ := l _ _ _ _ ha ha ha ha
    rw [g.age _ i] at hx
    rw [g.rad _ i _ _ (h.ages.sub _ i hx)]
    exact h.refl.hit _ i _ hx
  · intro a ha F hf hn hs x hx
    obtain ⟨S,h,g,i,_⟩ := l _ _ _ _ ha ha ha ha
    rw [g.age _ i] at hx hs
    obtain ⟨y,hy,he⟩ := h.refl.near _ i _ hf hn hs _ hx
    have hx' := h.ages.sub _ i hx
    exact ⟨y,hy,by rw [g.rad _ i _ _ hx',g.d hx' (h.ages.sub _ i (hs hy))]; exact he⟩
  · intro a ha F hf hn hs x hx
    obtain ⟨S,h,g,i,j,_⟩ := l _ _ _ _ ha hx ha hx
    rw [g.age _ i] at hs
    rw [g.rad _ i _ _ j]
    exact h.refl.pos _ i _ hf hn hs _ j
  · intro a ha F hf hn hs x hx y hy
    obtain ⟨S,h,g,i,j,k,_⟩ := l _ _ _ _ ha hx hy hy
    rw [g.age _ i] at hs
    rw [g.rad _ i _ _ j,g.rad _ i _ _ k,g.d j k]
    exact h.refl.lip _ i _ hf hn hs _ j _ k
  · intro a ha x hx ε hε
    obtain ⟨S,h,g,i,j,_⟩ := l _ _ _ _ ha hx ha hx
    obtain ⟨F,hf,hn,hs,he⟩ := h.refl.tight _ i _ j ε hε
    rw [g.age _ i]
    exact ⟨F,hf,hn,hs,by rw [g.rad _ i _ _ j]; exact he⟩
  · intro a ha F G hf hn hs ht x hx
    obtain ⟨S,h,g,i,j,_⟩ := l _ _ _ _ ha hx ha hx
    rw [g.age _ i] at ht
    rw [g.rad _ i _ _ j,g.rad _ i _ _ j]
    exact h.refl.mono _ i _ _ hf hn hs ht _ j
  intro a ha F G H hf hg hh v hv n r hr flag x hx y hy z hz ε hε
  obtain ⟨S,h,g,i,j,k,m⟩ := l _ _ _ _ ha hx hy hz
  unfold Tests at hf hg hh
  rw [g.age _ i] at hf hg hh
  obtain ⟨u,hu,w,hw,t,ht,he⟩ := h.refl.descend _ i _ _ _ hf hg hh v hv n r hr flag
    _ j _ k _ m ε hε
  rw [g.age _ i]
  have q := h.ages.sub _ i
  refine ⟨u,hu,w,hw,t,ht,?_⟩
  rw [g.loss j k m,g.loss (q hu) (q hw) (q ht),g.test i j,g.test i k,g.test i m,
    g.test i (q hu),g.test i (q hw),g.test i (q ht)]
  exact he


private abbrev Model := {S : Scene // Good S}
private def extendsModel (S T : Model) := Ext S.val T.val

private lemma limit_chain (C : Set Model) (hc : IsChain extendsModel C) (hne : C.Nonempty) :
    ∃ T : Model, ∀ S ∈ C, extendsModel S T := by
  classical
  obtain ⟨O,ho⟩ := hne
  have cmp (A : Model) (ha : A ∈ C) (B : Model) (hb : B ∈ C) :
      Ext A.val B.val ∨ Ext B.val A.val := by
    by_cases h : A = B
    · subst B; exact Or.inl (.refl _)
    exact hc ha hb h
  let U : Set N := {x | ∃ S ∈ C, x ∈ S.val.U}
  have two (x y : N) (hx : x ∈ U) (hy : y ∈ U) :
      ∃ S ∈ C, x ∈ S.val.U ∧ y ∈ S.val.U := by
    obtain ⟨A,ha,hx⟩ := hx
    obtain ⟨B,hb,hy⟩ := hy
    rcases cmp _ ha _ hb with he|he
    · exact ⟨B,hb,he.sub hx,hy⟩
    exact ⟨A,ha,hx,he.sub hy⟩
  let _ : Nonempty Model := ⟨O⟩
  have both := two
  choose! F hF hx hy using both
  let T : Scene :=
    { U := U
      age := fun x => (F x x).val.age x
      p := fun x => (F x x).val.p x
      b := fun x y => (F x y).val.b x y
      c := fun x y => (F x y).val.c x y
      rad := fun a G x => (F a x).val.rad a G x }
  have sub (A : Model) (ha : A ∈ C) : Ext A.val T := by
    have hm {x} (h : x ∈ A.val.U) : x ∈ U := ⟨A,ha,h⟩
    constructor
    · exact fun _ h => hm h
    · intro x h
      rcases cmp _ ha _ (hF x x (hm h) (hm h)) with he|he
      · exact he.age _ h
      exact (he.age _ (hx _ _ (hm h) (hm h))).symm
    · intro x h
      rcases cmp _ ha _ (hF x x (hm h) (hm h)) with he|he
      · exact he.p _ h
      exact (he.p _ (hx _ _ (hm h) (hm h))).symm
    · intro x h y k
      rcases cmp _ ha _ (hF x y (hm h) (hm k)) with he|he
      · exact he.b _ h _ k
      exact (he.b _ (hx _ _ (hm h) (hm k)) _ (hy _ _ (hm h) (hm k))).symm
    · intro x h y k
      rcases cmp _ ha _ (hF x y (hm h) (hm k)) with he|he
      · exact he.c _ h _ k
      exact (he.c _ (hx _ _ (hm h) (hm k)) _ (hy _ _ (hm h) (hm k))).symm
    intro x h G y k
    rcases cmp _ ha _ (hF x y (hm h) (hm k)) with he|he
    · exact he.rad _ h _ _ k
    exact (he.rad _ (hx _ _ (hm h) (hm k)) _ _ (hy _ _ (hm h) (hm k))).symm
  have hl : Local T := by
    intro x y z w i j k m
    obtain ⟨A,ha,h₁,h₂⟩ := two _ _ i j
    obtain ⟨B,hb,h₃,h₄⟩ := two _ _ k m
    rcases cmp _ ha _ hb with he|he
    · exact ⟨_,B.property,sub _ hb,he.sub h₁,he.sub h₂,h₃,h₄⟩
    exact ⟨_,A.property,sub _ ha,h₁,h₂,he.sub h₃,he.sub h₄⟩
  have hne : T.U.Nonempty := ⟨_,(sub _ ho).sub (O.property.sound.base root)⟩
  exact ⟨⟨T,hl.sound hne,hl.ages,hl.lines,hl.cones,hl.reflects⟩,sub⟩

/-- Use maximality only for adjoining a missing point, segment or cone. -/
private lemma construct (first : Nonempty Model)
    (finish : ∀ S, Good S → ¬ Done S S.U → ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U)
    (bridge : ∀ S, Good S → Done S S.U → ∀ x ∈ S.U, ∀ y ∈ S.U, x ≠ y →
      ¬ S.onPair x y → ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U)
    (cone : ∀ S, Good S → Done S S.U → ∀ a ∈ S.U, ∀ k, key a k ∉ S.U →
      ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U) :
    type_of% @OMA.S_mo_429553.main := by
  obtain ⟨⟨S,h⟩,hm⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := extendsModel) limit_chain (fun e f => Ext.trans e f)
  have forbid : ¬ ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U := by
    rintro ⟨T,ht,e,hn⟩
    exact hn ((show Ext T S from hm ⟨T,ht⟩ e).sub)
  have hd : Done S S.U := by_contradiction fun hn => forbid (finish S h hn)
  exact h.finish (fun a ha k => by_contradiction fun hn => forbid (cone S h hd a ha k hn))
    (fun x hx y hy hne => by_contradiction fun hn => forbid (bridge S h hd x hx y hy hne hn)) hd


private def radius (d : Score) (F : Set N) (x : N) := sInf (d x '' F)

private lemma radius_attained {F : Set N} (hf : F.Finite) (hn : F.Nonempty) (d : Score) (x) :
    ∃ y ∈ F, d x y = radius d F x :=
  by
    classical
    obtain ⟨y,hy,he⟩ := hf.toFinset.exists_min_image (d x)
      (by obtain ⟨y,hy⟩ := hn; exact ⟨y,(hf.mem_toFinset).mpr hy⟩)
    simp only [hf.mem_toFinset] at hy he
    exact ⟨y,hy,le_antisymm (le_csInf (hn.image _) (by rintro _ ⟨t,ht,rfl⟩; exact he t ht))
      (csInf_le (hf.image _).bddBelow (mem_image_of_mem _ hy))⟩

private lemma radius_le {F : Set N} (hf : F.Finite) (d : Score) (x) {y} (hy : y ∈ F) :
    radius d F x ≤ d x y := csInf_le (hf.image _).bddBelow (mem_image_of_mem _ hy)

/-- An extension by a single new level. -/
private structure Next (S T : Scene) : Prop extends Ext S T where
  top : ∀ x ∈ T.U, x ∉ S.U → T.age x = T.U
  radii : ∀ a ∈ T.U, a ∉ S.U → ∀ F x, T.rad a F x = radius T.d F x

private lemma Next.earlier (e : Next S T) (h : Good S) (hx : x ∈ T.U) (hn : x ∉ S.U) :
    T.old y x ↔ y ∈ S.U := by
  unfold Scene.old
  rw [e.top _ hx hn]
  by_cases hy : y ∈ S.U
  · rw [e.age _ hy]
    exact iff_of_true ⟨e.sub hy,fun i => hn (h.ages.sub _ hy i)⟩ hy
  exact iff_of_false (fun k => k.2 ((e.top _ k.1 hy).symm ▸ hx)) hy

private lemma Next.ages (e : Next S T) (h : Good S) (hd : Done T T.U)
    (hl : ∀ u, N.lim u ∈ T.U → N.lim u ∉ S.U → ∀ n, u n ∈ T.U) : Ages T := by
  have sub (x) (hx : x ∈ T.U) : T.age x ⊆ T.U := by
    by_cases k : x ∈ S.U
    · rw [e.age _ k]; exact (h.ages.sub _ k).trans e.sub
    rw [e.top x hx k]
  constructor
  · intro x hx y
    by_cases k : x ∈ S.U
    · rw [e.age _ k]; exact h.ages.first _ k _
    rw [e.top _ hx k]; exact e.sub (h.sound.base y)
  · intro x hx
    by_cases k : x ∈ S.U
    · rw [e.age _ k]; exact h.ages.mem _ k
    rw [e.top _ hx k]; exact hx
  · exact sub
  · intro x hx y hy
    by_cases k : x ∈ S.U
    · rw [e.age _ k] at hy ⊢
      rw [e.age _ (h.ages.sub _ k hy)]
      exact h.ages.down _ k _ hy
    rw [e.top x hx k] at hy ⊢; exact sub y hy
  · intro x hx y hy
    by_cases i : x ∈ S.U
    · by_cases j : y ∈ S.U
      · rw [e.age _ i,e.age _ j]; exact h.ages.total _ i _ j
      left; rw [e.top _ hy j]; exact hx
    right; rw [e.top _ hx i]; exact hy
  · intro x hx
    by_cases i : x ∈ S.U
    · rw [e.age _ i]; exact e.toExt.done (h.ages.sub _ i) (h.ages.done _ i)
    rw [e.top _ hx i]; exact hd
  intro u hu n
  by_cases i : N.lim u ∈ S.U
  · rw [e.age _ i]; exact h.ages.lim u i n
  rw [e.top _ hu i]; exact hl u hu i n

private lemma Next.old_cones (e : Next S T) (h : Good S)
    (ht : ∀ a k z, N.tip a k z ∈ T.U → N.tip a k z ∈ S.U)
    (hs : ∀ a k x t, N.side a k x t ∈ T.U → N.side a k x t ∈ S.U) :
    Cones T := by
  have hold {a k} (he : key a k ∈ T.U) : key a k ∈ S.U := ht _ _ _ he
  constructor
  · exact fun _ _ _ i => e.sub (h.cones.tips _ _ _ (ht _ _ _ i))
  · exact fun _ _ _ _ i => e.sub (h.cones.sides _ _ _ _ (hs _ _ _ _ i))
  · exact fun _ _ i => (e.old h.ages (hold i)).mpr (h.cones.anchor _ _ (hold i))
  · intro a k b l i j hh
    rw [e.age _ (hold i),e.age _ (hold j)] at hh
    exact h.cones.unique _ _ _ _ (hold i) (hold j) hh
  · intro a k i x _ ox t
    have hi := hold i
    rw [e.old h.ages hi] at ox
    have hx := h.ages.sub _ hi ox.1
    obtain ⟨hm,hp⟩ := h.cones.act _ _ hi _ hx ox t
    rw [e.run _ _ _ hx,e.age _ hi,e.p _ (h.ages.sub _ hi hm),e.p _ hx]
    exact ⟨hm,hp⟩
  · intro a k i x _ ox y _ oy t u
    have hi := hold i
    rw [e.old h.ages hi] at ox oy
    have hx := h.ages.sub _ hi ox.1
    have hy := h.ages.sub _ hi oy.1
    have h₁ := h.ages.sub _ hi (h.cones.act _ _ hi _ hx ox t).1
    have h₂ := h.ages.sub _ hi (h.cones.act _ _ hi _ hy oy u).1
    rw [e.run _ _ _ hx,e.run _ _ _ hy,e.d h₁ h₂,e.d hx hy]
    exact h.cones.lip _ _ hi _ hx ox _ hy oy _ _
  intro a k i x _ ox w _ ow t
  have hi := hold i
  rw [e.old h.ages hi] at ox ow
  have hx := h.ages.sub _ hi ox.1
  have hw := h.ages.sub _ hi ow.1
  have ha := h.ages.sub _ hi (h.cones.anchor _ _ hi).1
  have ht' := h.ages.sub _ hi (h.cones.act _ _ hi _ hx ox t).1
  rw [e.run _ _ _ hx,e.p _ hx,e.p _ hw,e.b _ ht' _ hw,e.c _ ht' _ hw,e.b _ hx _ hw,
    e.c _ hx _ hw,e.b _ ha _ hw,e.c _ ha _ hw]
  exact h.cones.bound _ _ hi _ hx ox _ hw ow _

private def FarTriple (S : Scene) (x y z : N) :=
  x ∈ S.U ∧ y ∈ S.U ∧ z ∈ S.U ∧ x ≠ y ∧ y ≠ z ∧ S.gap x y z = 0

private lemma Next.old_lines (e : Next S T) (h : Good S)
    (hl : ∀ a b t, N.edge a b t ∈ T.U → N.edge a b t ∈ S.U)
    (hs : ∀ x y z, FarTriple T x y z → T.aligned x y z) : Lines T := by
  have hold {a b} (i : T.bar a b) : S.bar a b := hl _ _ _ i
  constructor
  · intro a b t ht
    have hh := h.lines.edge _ _ _ (hl _ _ _ ht)
    exact ⟨hh.1,e.sub hh.2⟩
  · intro a b i
    rw [e.old h.ages (hold i),e.old h.ages (hold i)]
    exact h.lines.born _ _ (hold i)
  · intro a b i t ht
    obtain ⟨j,k⟩ := h.lines.whole _ _ (hold i) _ ht
    exact ⟨e.sub j,by rw [e.age _ j,e.age _ (hold i),k]⟩
  · intro a b i u v
    have j := hold i
    have hu := h.mem_edge j u
    have hv := h.mem_edge j v
    rw [e.b _ hu _ hv,e.c _ hu _ hv,e.b _ (h.left j) _ (h.right j),
      e.c _ (h.left j) _ (h.right j)]
    exact h.lines.speed _ _ j u v
  · intro a b i t ht w _ ow
    have j := hold i
    rw [e.old h.ages j] at ow
    have hw := h.ages.sub _ j ow.1
    rw [e.c _ (h.mem_edge j t) _ hw,e.c _ (h.left j) _ (h.right j)]
    exact h.lines.apart _ _ j t ht w hw ow
  · intro a b c d x y hn i j k l
    exact h.lines.distinct a b c d _ _ hn ⟨hold i.1,i.2⟩ ⟨hold j.1,j.2⟩
      ⟨hold k.1,k.2⟩ ⟨hold l.1,l.2⟩
  exact fun x hx y hy z hz hn hm he => hs _ _ _ ⟨hx,hy,hz,hn,hm,he⟩


/-- Prove the reflection clauses for previous levels only. At the current
level one simply uses distance to a finite set. -/
private structure Back (T : Scene) (old : Set N) : Prop where
  hit : ∀ a ∈ old, ∀ x ∈ T.age a, T.rad a {x} x ≤ 0
  near : ∀ a ∈ old, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ T.age a →
    ∀ x ∈ T.age a, ∃ y ∈ F, T.d x y ≤ T.rad a F x
  pos : ∀ a ∈ old, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ T.age a →
    ∀ x ∈ T.U, 0 ≤ T.rad a F x
  lip : ∀ a ∈ old, ∀ F : Set N, F.Finite → F.Nonempty → F ⊆ T.age a →
    ∀ x ∈ T.U, ∀ y ∈ T.U, T.rad a F x ≤ T.rad a F y + T.d x y
  tight : ∀ a ∈ old, ∀ x ∈ T.U, ∀ ε : ℝ, 0 < ε →
    ∃ F : Set N, F.Finite ∧ F.Nonempty ∧ F ⊆ T.age a ∧ T.rad a F x < ε
  mono : ∀ a ∈ old, ∀ F G : Set N, G.Finite → F.Nonempty → F ⊆ G → G ⊆ T.age a →
    ∀ x ∈ T.U, T.rad a G x ≤ T.rad a F x
  descend : ∀ a ∈ old, ∀ F G H, Tests T a F → Tests T a G → Tests T a H →
    ∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i) → ∀ n, ∀ r : ℝ, 0 ≤ r → ∀ flag : Bool,
    ∀ x ∈ T.U, ∀ y ∈ T.U, ∀ z ∈ T.U, ∀ ε : ℝ, 0 < ε →
    ∃ u ∈ T.age a, ∃ w ∈ T.age a, ∃ t ∈ T.age a,
      r*T.loss flag u w t + T.test a F v n u + T.test a G v n w + T.test a H v n t <
      r*T.loss flag x y z + T.test a F v n x + T.test a G v n y + T.test a H v n z + ε

private lemma reflection {old : Set N} (h : Sound T)
    (top : ∀ a ∈ T.U, a ∉ old → T.age a = T.U)
    (rad : ∀ a ∈ T.U, a ∉ old → ∀ F x, T.rad a F x = radius T.d F x)
    (prev : Back T old) : Reflects T := by
  constructor
  · intro a ha x hx
    by_cases i : a ∈ old
    · exact prev.hit a i x hx
    rw [top _ ha i] at hx
    rw [rad _ ha i]
    exact (radius_le (finite_singleton _) T.d x (mem_singleton x)).trans_eq (h.sd.self _ hx)
  · intro a ha F hf hn hs x hx
    by_cases i : a ∈ old
    · exact prev.near _ i _ hf hn hs x hx
    rw [rad _ ha i]
    obtain ⟨y,hy,he⟩ := radius_attained hf hn T.d x
    exact ⟨y,hy,he.le⟩
  · intro a ha F hf hn hs x hx
    by_cases i : a ∈ old
    · exact prev.pos _ i _ hf hn hs x hx
    rw [rad _ ha i]
    rw [top _ ha i] at hs
    obtain ⟨y,hy,he⟩ := radius_attained hf hn T.d x
    exact (h.sd.nonneg hx (hs hy)).trans_eq he
  · intro a ha F hf hn hs x hx y hy
    by_cases i : a ∈ old
    · exact prev.lip _ i _ hf hn hs x hx y hy
    rw [rad _ ha i,rad _ ha i]
    rw [top _ ha i] at hs
    obtain ⟨z,hz,he⟩ := radius_attained hf hn T.d y
    exact (radius_le hf _ _ hz).trans (by linarith [h.sd.tri _ hx _ hy _ (hs hz)])
  · intro a ha x hx ε he
    by_cases i : a ∈ old
    · exact prev.tight _ i x hx ε he
    rw [top _ ha i]
    exact ⟨{x},finite_singleton _,singleton_nonempty _,singleton_subset_iff.mpr hx,
      by rw [rad _ ha i]; exact (radius_le (finite_singleton _) T.d x
        (mem_singleton x)).trans_lt ((h.sd.self _ hx).trans_lt he)⟩
  · intro a ha F G hg hn hs ht x hx
    by_cases i : a ∈ old
    · exact prev.mono _ i _ _ hg hn hs ht x hx
    rw [rad _ ha i,rad _ ha i]
    obtain ⟨y,hy,he⟩ := radius_attained (hg.subset hs) hn T.d x
    exact (radius_le hg _ _ (hs hy)).trans_eq he
  intro a ha F G H hf hg hh v hv n r hr flag x hx y hy z hz ε hε
  by_cases i : a ∈ old
  · exact prev.descend _ i F G H hf hg hh v hv n r hr flag x hx y hy z hz ε hε
  rw [top _ ha i]
  exact ⟨x,hx,y,hy,z,hz,lt_add_of_pos_right _ hε⟩

private def squash (t : ℝ) := t / (1+t)

private lemma squash_nn {t} (ht : 0 ≤ t) : 0 ≤ squash t := by unfold squash; positivity
private lemma squash_lt {t} (ht : 0 ≤ t) : squash t < 1 := by
  unfold squash; rw [div_lt_one (by linarith : 0 < 1+t)]; linarith
private lemma squash_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : squash s ≤ squash t := by
  have ht := hs.trans h
  unfold squash
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma squash_strict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    squash (s+t) < squash s + squash t := by
  unfold squash
  rw [add_div]
  exact add_lt_add (div_lt_div_of_pos_left hs (by positivity) (by linarith))
    (div_lt_div_of_pos_left ht (by positivity) (by linarith))

private lemma squash_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    squash (s+t) ≤ squash s + squash t := by
  rcases hs.eq_or_lt with e|h
  · simp [← e,squash]
  rcases ht.eq_or_lt with e|k
  · simp [← e,squash]
  exact (squash_strict h k).le

private def primitive : N → B
  | .start x => x
  | _ => root
private def ground : Scene :=
  { U := range N.start
    age := fun _ => range N.start
    p := primitive
    b := fun x y => dist (primitive x) (primitive y)
    c := fun x y => squash (dist (primitive x) (primitive y))
    rad := fun _ => radius (fun x y => dist (primitive x) (primitive y) +
      squash (dist (primitive x) (primitive y))) }

private lemma diam (x y : B) : dist x y ≤ 1 := by
  have h := Tiling.step_le (Tiling.max_step x.raw y.raw)
  rwa [Tiling.canonical,Tiling.canonical] at h

private lemma ground_sound : Sound ground := by
  constructor
  · exact ⟨fun _ _ => dist_self _,fun _ _ _ _ => dist_comm ..,
      fun _ _ _ _ _ _ => dist_triangle ..⟩
  · refine ⟨fun x _ => by simp [ground,squash],fun x _ y _ =>
      congrArg squash (dist_comm (primitive x) (primitive y)),?_⟩
    intro x _ y _ z _
    exact (squash_mono dist_nonneg (dist_triangle (primitive x) (primitive y)
      (primitive z))).trans (squash_sub dist_nonneg dist_nonneg)
  · exact fun _ _ _ _ => le_rfl
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    change dist x y / (1+dist x y) = 0 at he
    have hn : 1+dist x y ≠ 0 := by positivity
    exact congrArg _ (dist_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hn))
  · exact fun _ _ _ _ => diam _ _
  · intro x _
    exact (squash_lt (dist_nonneg (x := primitive x) (y := root))).le.trans (by norm_num)
  · exact fun x => ⟨x,rfl⟩
  · intro; rfl
  · intros; rfl
  intros; rfl

private lemma ground_done : Done ground ground.U := by
  intro u hu hc
  have hs : CauchySeq (primitive ∘ u) := Metric.cauchySeq_iff.mpr (by
    intro ε he
    obtain ⟨k,hk⟩ := hc ε he
    exact ⟨k,fun i hi j hj => (ground_sound.ble (hu i) (hu j)).trans_lt (hk i hi j hj)⟩)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨.start b,⟨b,rfl⟩,?_⟩
  have h := tendsto_iff_dist_tendsto_zero.mp hb
  have h' := h.add (h.div (tendsto_const_nhds.add h) (by norm_num : (1:ℝ)+0 ≠ 0))
  simp only [zero_div,zero_add] at h'
  exact h'

private lemma initial : Nonempty Model := by
  refine ⟨ground,ground_sound,?_,?_,?_,?_⟩
  · exact ⟨fun _ _ x => ⟨x,rfl⟩,fun _ h => h,fun _ _ => subset_rfl,
      fun _ _ _ _ => subset_rfl,fun _ h _ _ => Or.inl h,fun _ _ => ground_done,
      by rintro u ⟨x,h⟩; cases h⟩
  · have hn (a b : N) : ¬ ground.bar a b := by rintro ⟨x,h⟩; cases h
    constructor
    · rintro _ _ _ ⟨_,h⟩; cases h
    · exact fun a b h => (hn a b h).elim
    · exact fun a b h => (hn a b h).elim
    · exact fun a b h => (hn a b h).elim
    · exact fun a b h => (hn a b h).elim
    · intro a b _ _ _ _ _ h; exact (hn a b h.1).elim
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ hi hj he
    have h₁ := dist_pos.mpr (show x ≠ y from fun e => hi (congrArg _ e))
    have h₂ := dist_pos.mpr (show y ≠ z from fun e => hj (congrArg _ e))
    change squash (dist x y)+squash (dist y z)-squash (dist x z)=0 at he
    linarith [(squash_mono dist_nonneg (dist_triangle x y z)).trans_lt (squash_strict h₁ h₂)]
  · constructor
    · rintro _ _ _ ⟨_,h⟩; cases h
    · rintro _ _ _ _ ⟨_,h⟩; cases h
    · rintro _ _ ⟨_,h⟩; cases h
    · rintro _ _ _ _ ⟨_,h⟩; cases h
    all_goals rintro _ _ ⟨_,h⟩; cases h
  apply reflection (old := ∅) ground_sound (by intros; rfl) (by intros; rfl)
  constructor <;> intro a ha <;> exact (notMem_empty a ha).elim


/-- Positive averaging on a finite set of possible destinations. -/
private structure Draw (S : Scene) where
  supp : Set N
  fin : supp.Finite
  ne : supp.Nonempty
  sub : supp ⊆ S.U
  avg : (N → ℝ) →ₗ[ℝ] ℝ
  const : ∀ r, avg (fun _ => r) = r
  mono : ∀ {f g}, (∀ x ∈ supp, f x ≤ g x) → avg f ≤ avg g

private lemma Draw.congr (D : Draw S) {f g} (he : ∀ x ∈ D.supp, f x = g x) :
    D.avg f = D.avg g :=
  le_antisymm (D.mono fun x hx => (he x hx).le) (D.mono fun x hx => (he x hx).ge)

private lemma Draw.lt (D : Draw S) {f : N → ℝ} {r : ℝ}
    (h : ∀ x ∈ D.supp, f x < r) : D.avg f < r := by
  classical
  obtain ⟨i,hi,hm⟩ := D.fin.toFinset.exists_max_image f
    (by obtain ⟨i,hi⟩ := D.ne; exact ⟨i,D.fin.mem_toFinset.mpr hi⟩)
  simp only [D.fin.mem_toFinset] at hi hm
  exact (D.mono (g := fun _ => f i) hm).trans_lt ((D.const _).trans_lt (h i hi))

private def toss (t : ℝ) (f : N → ℝ) (r : ℝ) (x : N) :=
  if r ≤ t then f x else 0

private structure Roll (D : Draw S) (a b c : ℝ) where
  E : (ℝ → N → ℝ) →ₗ[ℝ] ℝ
  const : ∀ r, E (fun _ _ => r) = r
  mono : ∀ {f g}, (∀ r, ∀ x ∈ D.supp, f r x ≤ g r x) → E f ≤ E g
  calcT : ∀ t ∈ ({a,b,c} : Set ℝ), ∀ f, E (toss t f) = t * D.avg f

private lemma rolls (D : Draw S) (a b c : I) : Nonempty (Roll D a.val b.val c.val) := by
  let u := min a.val (min b.val c.val)
  let v := max (min a.val b.val) (min (max a.val b.val) c.val)
  let w := max a.val (max b.val c.val)
  have h₀ : 0 ≤ u := le_min a.property.1 (le_min b.property.1 c.property.1)
  have h₁ : u ≤ v := by unfold u v; grind
  have h₂ : v ≤ w := by unfold v w; grind
  have h₃ : w ≤ 1 := max_le a.property.2 (max_le b.property.2 c.property.2)
  have he (t) (ht : t ∈ ({a.val,b.val,c.val} : Set ℝ)) : t = u ∨ t = v ∨ t = w := by
    unfold u v w; simp only [mem_insert_iff,mem_singleton_iff] at ht; grind
  let L (t : ℝ) : (ℝ → N → ℝ) →ₗ[ℝ] ℝ :=
    D.avg.comp (LinearMap.proj t)
  let E := u • L u + (v-u) • L v + (w-v) • L w + (1-w) • L 2
  have formula (f) : E f = u*D.avg (f u) + (v-u)*D.avg (f v) +
      (w-v)*D.avg (f w) + (1-w)*D.avg (f 2) := rfl
  refine ⟨E,fun r => ?_,?_,?_⟩
  · rw [formula,D.const]; ring
  · intro f g hh
    rw [formula,formula]
    have q (t) : D.avg (f t) ≤ D.avg (g t) := D.mono (hh t)
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q _) h₀)
      (mul_le_mul_of_nonneg_left (q _) (sub_nonneg.mpr h₁)))
      (mul_le_mul_of_nonneg_left (q _) (sub_nonneg.mpr h₂)))
      (mul_le_mul_of_nonneg_left (q _) (sub_nonneg.mpr h₃))
  intro t ht f
  have eq (s : ℝ) : D.avg (toss t f s) = if s ≤ t then D.avg f else 0 := by
    by_cases h : s ≤ t
    · rw [if_pos h]; exact D.congr fun _ _ => if_pos h
    rw [if_neg h,← D.const 0]; exact D.congr fun _ _ => if_neg h
  rw [formula,eq,eq,eq,eq]
  have ht' : t ≤ w := by rcases he t ht with rfl|rfl|rfl <;> linarith
  have hut : u ≤ t := by rcases he t ht with rfl|rfl|rfl <;> linarith
  rw [if_pos hut,if_neg (by linarith : ¬ (2:ℝ) ≤ t)]
  have q := he t ht
  by_cases hw : w ≤ t
  · rw [if_pos hw,if_pos (h₂.trans hw), le_antisymm ht' hw]; ring
  rw [if_neg hw]
  by_cases hv : v ≤ t
  · have hv' : t ≤ v := by rcases q with e|e|e <;> linarith
    rw [if_pos hv,le_antisymm hv' hv]; ring
  have hu : t = u := by rcases q with e|e|e <;> linarith
  rw [if_neg hv,hu]; ring

private lemma Roll.congr {D : Draw S} {a b c} (m : Roll D a b c) {f g}
    (he : ∀ r, ∀ x ∈ D.supp, f r x = g r x) : m.E f = m.E g :=
  le_antisymm (m.mono fun r x hx => (he r x hx).le) (m.mono fun r x hx => (he r x hx).ge)

private structure Plan (S : Scene) where
  U : Set N
  sub : S.U ⊆ U
  p : N → B
  p0 : ∀ x ∈ S.U, p x = S.p x
  seed : N → N
  seed_mem : ∀ x ∈ U, seed x ∈ S.U
  seed0 : ∀ x ∈ S.U, seed x = x
  t : N → I
  t0 : ∀ x ∈ S.U, t x = 0
  D : Draw S
  extra : Score
  cost : Semi U extra
  extra0 : ∀ x ∈ S.U, ∀ y ∈ S.U, extra x y = 0
  save : ∀ x ∈ U,
    (t x).val * D.avg (fun v => S.c v (.start root)) + extra x (.start root) ≤ 2*(t x).val

namespace Plan
variable (P : Plan S)

private def r (x : N) := (P.t x).val
private def pick (x : N) (s : ℝ) (v : N) := if s ≤ P.r x then v else P.seed x
private def mean (F : N → ℝ) (x : N) :=
  (1-P.r x) * F (P.seed x) + P.r x * P.D.avg F
private def costAvg (d : Score) (x y : N) :=
  (1 - max (P.r x) (P.r y))*d (P.seed x) (P.seed y) +
    max (P.r y - P.r x) 0 * P.D.avg (fun v => d (P.seed x) v) +
    max (P.r x - P.r y) 0 * P.D.avg (fun v => d v (P.seed y))

private lemma picked {x} (hx : x ∈ P.U) (s) {v} (hv : v ∈ P.D.supp) : P.pick x s v ∈ S.U := by
  unfold pick; split
  · exact P.D.sub hv
  exact P.seed_mem x hx

private lemma mean_eq {a b c} (m : Roll P.D a b c) {x} (ht : P.r x ∈ ({a,b,c} : Set ℝ))
    (F : N → ℝ) : m.E (fun s v => F (P.pick x s v)) = P.mean F x := by
  have he : (fun s v => F (P.pick x s v)) =
      (fun (_:ℝ) (_:N) => F (P.seed x)) + toss (P.r x) (F - fun _ => F (P.seed x)) := by
    funext s v
    simp only [Pi.add_apply,Pi.sub_apply,pick,toss]
    split <;> ring
  rw [he,map_add,m.const,m.calcT _ ht,map_sub,P.D.const]
  unfold mean; ring

private lemma pair_le {a b c} (m : Roll P.D a b c) {x y}
    (ht : P.r x ∈ ({a,b,c} : Set ℝ)) (hu : P.r y ∈ ({a,b,c} : Set ℝ))
    (d : Score) (hd : Semi S.U d) (he : P.r x ≤ P.r y) :
    m.E (fun s v => d (P.pick x s v) (P.pick y s v)) = P.costAvg d x y := by
  let f := fun v => d (P.seed x) v
  let k := d (P.seed x) (P.seed y)
  calc
    _ = m.E ((fun _ _ => k) + toss (P.r y) (f - fun _ => k) - toss (P.r x) f) := by
      apply m.congr
      intro s v hv
      simp only [Pi.add_apply,Pi.sub_apply,pick,toss,k,f]
      by_cases h : s ≤ P.r x
      · rw [if_pos h,if_pos (h.trans he),if_pos (h.trans he),if_pos h,hd.self _ (P.D.sub hv)]
        ring
      rw [if_neg h, if_neg h]
      split <;> ring
    _ = _ := by
      rw [map_sub,map_add,m.const,m.calcT _ hu,m.calcT _ ht,map_sub,P.D.const]
      unfold costAvg
      rw [max_eq_right he,max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)]
      dsimp [k,f]; ring


private lemma cost_flip {x y} (hx : x ∈ P.U) (hy : y ∈ P.U) (d : Score) (hd : Semi S.U d) :
    P.costAvg d x y = P.costAvg d y x := by
  have e (x) (hx : x ∈ P.U) : P.D.avg (fun v => d (P.seed x) v) =
      P.D.avg (fun v => d v (P.seed x)) := P.D.congr fun v hv =>
    hd.flip _ (P.seed_mem x hx) _ (P.D.sub hv)
  unfold costAvg
  rw [max_comm (P.r x),hd.flip _ (P.seed_mem _ hx) _ (P.seed_mem _ hy),e x hx,e y hy]
  ring

private lemma pair {a b c} (m : Roll P.D a b c) {x y} (hx : x ∈ P.U) (hy : y ∈ P.U)
    (ht : P.r x ∈ ({a,b,c} : Set ℝ)) (hu : P.r y ∈ ({a,b,c} : Set ℝ))
    {d : Score} (hd : Semi S.U d) :
    m.E (fun s v => d (P.pick x s v) (P.pick y s v)) = P.costAvg d x y := by
  rcases le_total (P.r x) (P.r y) with he|he
  · exact P.pair_le m ht hu d hd he
  rw [P.cost_flip hx hy d hd, ← P.pair_le m hu ht d hd he]
  exact m.congr fun s v hv => hd.flip _ (P.picked hx s hv) _ (P.picked hy s hv)

private lemma semi {d} (hd : Semi S.U d) : Semi P.U (P.costAvg d) where
  self x hx := by simp [costAvg,hd.self _ (P.seed_mem x hx)]
  flip x hx y hy := P.cost_flip hx hy d hd
  tri x hx y hy z hz := by
    obtain ⟨m⟩ := rolls P.D (P.t x) (P.t y) (P.t z)
    have h₁ : P.r x ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
    have h₂ : P.r y ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
    have h₃ : P.r z ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
    rw [← P.pair m hx hz h₁ h₃ hd, ← P.pair m hx hy h₁ h₂ hd,
      ← P.pair m hy hz h₂ h₃ hd, ← map_add]
    exact m.mono fun s v hv => hd.tri _ (P.picked hx s hv) _ (P.picked hy s hv)
      _ (P.picked hz s hv)

private def big (x y) := max (P.costAvg S.b x y) (dist (P.p x) (P.p y))
private def tiny (x y) := P.costAvg S.c x y + P.extra x y

open scoped Classical in
private def out : Scene :=
  { U := P.U
    p := P.p
    age := fun x => if x ∈ S.U then S.age x else P.U
    b := P.big
    c := P.tiny
    rad := fun a F => if a ∈ S.U then P.mean (S.rad a F) else
      radius (fun x y => P.big x y + P.tiny x y) F }

private lemma unit (x) : 0 ≤ P.r x ∧ P.r x ≤ 1 := (P.t x).property

private lemma at_old (d : Score) (x) {y} (hy : y ∈ S.U) :
    P.costAvg d x y = P.mean (fun v => d v y) x := by
  have h : P.r y = 0 := congrArg Subtype.val (P.t0 _ hy)
  unfold costAvg mean
  rw [h,P.seed0 _ hy,max_eq_left (P.unit x).1,
    max_eq_right (sub_nonpos.mpr (P.unit x).1),sub_zero,max_eq_left (P.unit x).1]
  ring

private lemma old_mean {x} (hx : x ∈ S.U) (f : N → ℝ) : P.mean f x = f x := by
  have h : P.r x = 0 := congrArg Subtype.val (P.t0 _ hx)
  simp [mean,h,P.seed0 _ hx]

private lemma next (h : Sound S) : Next S P.out where
  sub := P.sub
  age _ hx := if_pos hx
  p := P.p0
  b x hx y hy := by
    change P.big x y = _
    rw [big,P.at_old _ _ hy,P.old_mean hx,P.p0 _ hx,P.p0 _ hy,max_eq_left (h.pb _ hx _ hy)]
  c x hx y hy := by
    change P.tiny x y = _
    rw [tiny,P.at_old _ _ hy,P.old_mean hx,P.extra0 _ hx _ hy,add_zero]
  rad a ha F x hx := by
    simp only [out,if_pos ha,P.old_mean hx]
  top _ _ hn := if_neg hn
  radii _ _ hn _ _ := by simp only [out,if_neg hn]; rfl

private lemma score (h : Sound S)
    (sep : ∀ x ∈ P.U, ∀ y ∈ P.U, P.tiny x y = 0 → x = y) : Sound P.out := by
  have b := P.semi h.sb
  have c := P.semi h.sc
  have e := P.next h
  have hv := h.base root
  constructor
  · constructor
    · intro x hx; change P.big x x = 0; simp [big,b.self _ hx]
    · intro x hx y hy; change P.big x y = P.big y x
      rw [big,big,b.flip _ hx _ hy,dist_comm]
    · intro x hx y hy z hz; change P.big x z ≤ P.big x y + P.big y z
      exact max_le ((b.tri _ hx _ hy _ hz).trans (add_le_add (le_max_left ..) (le_max_left ..)))
        ((dist_triangle _ _ _).trans (add_le_add (le_max_right ..) (le_max_right ..)))
  · constructor
    · intro x hx; change P.tiny x x = 0; simp [tiny,c.self _ hx,P.cost.self _ hx]
    · intro x hx y hy; change P.tiny x y = P.tiny y x
      rw [tiny,tiny,c.flip _ hx _ hy,P.cost.flip _ hx _ hy]
    · intro x hx y hy z hz; change P.tiny x z ≤ P.tiny x y + P.tiny y z
      unfold tiny; linarith [c.tri _ hx _ hy _ hz,P.cost.tri _ hx _ hy _ hz]
  · exact fun _ _ _ _ => le_max_right ..
  · exact sep
  · intro x hx y hy
    refine max_le ?_ (diam _ _)
    obtain ⟨m⟩ := rolls P.D (P.t x) (P.t y) (P.t y)
    have e' := P.pair m hx hy (by simp [r]) (by simp [r]) h.sb
    rw [← e']
    exact (m.mono (g := fun _ _ => 1) fun s v hv => h.small _ (P.picked hx s hv)
      _ (P.picked hy s hv)).trans_eq (m.const _)
  · intro x hx
    change P.costAvg _ _ _ + P.extra _ _ ≤ _
    rw [P.at_old _ _ hv,mean]
    have hs := P.save x hx
    change P.r x * _ + _ ≤ 2*P.r x at hs
    linarith [mul_le_mul_of_nonneg_left (h.cap _ (P.seed_mem x hx))
      (sub_nonneg.mpr (P.unit x).2)]
  · exact fun x => P.sub (h.base x)
  · exact fun x => (P.p0 _ (h.base _)).trans (h.retract _)
  · exact fun x y => (e.b _ (h.base _) _ (h.base _)).trans (h.initb _ _)
  exact fun x y => (e.c _ (h.base _) _ (h.base _)).trans (h.initc _ _)


private lemma mean_mono {x} (hx : x ∈ P.U) {f g : N → ℝ}
    (he : ∀ w ∈ S.U, f w ≤ g w) : P.mean f x ≤ P.mean g x :=
  add_le_add (mul_le_mul_of_nonneg_left (he _ (P.seed_mem _ hx)) (sub_nonneg.mpr (P.unit x).2))
    (mul_le_mul_of_nonneg_left (P.D.mono (fun w hw => he w (P.D.sub hw))) (P.unit x).1)

private lemma rad_old {a} (ha : a ∈ S.U) (F x) :
    P.out.rad a F x = P.mean (S.rad a F) x := by simp only [out,if_pos ha]

private lemma test_mean {a} (ha : a ∈ S.U) (F v n) (x)
    {i j k} (m : Roll P.D i j k) (ht : P.r x ∈ ({i,j,k} : Set ℝ)) :
    m.E (fun s w => S.test a F v n (P.pick x s w)) = P.out.test a F v n x := by
  have he : (fun s w => S.test a F v n (P.pick x s w)) =
      ∑ l ∈ Finset.range n, v l • (fun s w => S.rad a (F l) (P.pick x s w)) := by
    funext s w
    simp [Scene.test,Finset.sum_apply]
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul,smul_eq_mul,P.mean_eq m ht,P.rad_old ha]

private lemma gap_mean (h : Sound S) {x y z} (hx : x ∈ P.U) (hy : y ∈ P.U) (hz : z ∈ P.U)
    {i j k} (m : Roll P.D i j k) (hi : P.r x ∈ ({i,j,k} : Set ℝ))
    (hj : P.r y ∈ ({i,j,k} : Set ℝ)) (hk : P.r z ∈ ({i,j,k} : Set ℝ)) :
    m.E (fun s w => S.gap (P.pick x s w) (P.pick y s w) (P.pick z s w)) ≤ P.out.gap x y z := by
  let g := fun a b s w => S.c (P.pick a s w) (P.pick b s w)
  change m.E (g x y + g y z - g x z) ≤ P.tiny x y + P.tiny y z - P.tiny x z
  rw [map_sub,map_add]
  unfold g tiny
  rw [P.pair m hx hy hi hj h.sc,P.pair m hy hz hj hk h.sc,P.pair m hx hz hi hk h.sc]
  linarith [P.cost.tri _ hx _ hy _ hz]

private lemma reflects (h : Good S) (ht : Sound P.out) : Reflects P.out := by
  classical
  have e := P.next h.sound
  apply reflection ht e.top e.radii
  constructor
  · intro a ha x hx
    rw [e.age _ ha] at hx
    rw [e.rad _ ha _ _ (h.ages.sub _ ha hx)]
    exact h.refl.hit _ ha _ hx
  · intro a ha F hf hn hs x hx
    rw [e.age _ ha] at hs hx
    obtain ⟨y,hy,he⟩ := h.refl.near a ha F hf hn hs x hx
    have i := h.ages.sub _ ha hx
    exact ⟨y,hy,by rw [e.d i (h.ages.sub _ ha (hs hy)),e.rad _ ha _ _ i]; exact he⟩
  · intro a ha F hf hn hs x hx
    rw [e.age _ ha] at hs
    rw [P.rad_old ha]
    have hm := P.mean_mono hx (f := fun _ => 0) (h.refl.pos _ ha _ hf hn hs)
    simpa only [mean,P.D.const,mul_zero,zero_add] using hm
  · intro a ha F hf hn hs x hx y hy
    rw [e.age _ ha] at hs
    obtain ⟨m⟩ := rolls P.D (P.t x) (P.t y) (P.t y)
    have hi : P.r x ∈ ({P.r x,P.r y,P.r y} : Set ℝ) := by simp
    have hj : P.r y ∈ ({P.r x,P.r y,P.r y} : Set ℝ) := by simp
    let g (x) := fun s v => S.rad a F (P.pick x s v)
    let d (s : ℝ) (v : N) := S.d (P.pick x s v) (P.pick y s v)
    have hh : m.E (g x) ≤ m.E (g y + d) :=
      m.mono fun s v hv => h.refl.lip a ha F hf hn hs _ (P.picked hx s hv) _ (P.picked hy s hv)
    have hh' : d = (fun s v => S.b (P.pick x s v) (P.pick y s v)) +
        (fun s v => S.c (P.pick x s v) (P.pick y s v)) := rfl
    unfold g at hh
    rw [hh',map_add,map_add,P.mean_eq m hi,P.mean_eq m hj,
      P.pair m hx hy hi hj h.sound.sb,P.pair m hx hy hi hj h.sound.sc] at hh
    rw [P.rad_old ha,P.rad_old ha]
    change _ ≤ _ + (P.big x y + P.tiny x y)
    unfold tiny
    have hb : P.costAvg S.b x y ≤ P.big x y := le_max_left ..
    linarith [P.cost.nonneg hx hy]
  · intro a ha x hx ε hε
    let V := insert (P.seed x) P.D.supp
    have hv : V.Finite := P.D.fin.insert _
    have hs : V ⊆ S.U := insert_subset (P.seed_mem _ hx) P.D.sub
    choose! F hf hn hg hk using fun w (hw : w ∈ V) => h.refl.tight _ ha _ (hs hw) ε hε
    let G := ⋃ w ∈ V, F w
    have g₁ : G.Finite := hv.biUnion hf
    have g₂ : G.Nonempty := (hn _ (show P.seed x ∈ V from Or.inl rfl)).mono
      (subset_biUnion_of_mem (show P.seed x ∈ V from Or.inl rfl))
    have g₃ : G ⊆ S.age a := iUnion₂_subset hg
    have g₄ (v) (hv : v ∈ V) : S.rad a G v < ε :=
      (h.refl.mono _ ha _ _ g₁ (hn v hv) (subset_biUnion_of_mem hv) g₃ _ (hs hv)).trans_lt (hk _ hv)
    refine ⟨G,g₁,g₂,by rw [e.age _ ha]; exact g₃,?_⟩
    rw [P.rad_old ha,mean]
    have h₁ := g₄ _ (show P.seed x ∈ V from Or.inl rfl)
    have h₂ := P.D.lt (f := S.rad a G) fun v hv => g₄ _ (mem_insert_of_mem _ hv)
    rcases (P.unit x).1.eq_or_lt with h₀|h₀
    · rw [← h₀]; linarith
    linarith [mul_lt_mul_of_pos_left h₂ h₀,
      mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr (P.unit x).2)]
  · intro a ha F G hf hn hs hg x hx
    rw [e.age _ ha] at hg
    rw [P.rad_old ha,P.rad_old ha]
    exact P.mean_mono hx (h.refl.mono _ ha F G hf hn hs hg)
  intro a ha F G H hf hg hh v hv n r hr flag x hx y hy z hz ε hε
  unfold Tests at hf hg hh
  rw [e.age _ ha] at hf hg hh ⊢
  obtain ⟨m⟩ := rolls P.D (P.t x) (P.t y) (P.t z)
  have hi : P.r x ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
  have hj : P.r y ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
  have hk : P.r z ∈ ({P.r x,P.r y,P.r z} : Set ℝ) := by simp
  let A := fun x y z => r*S.loss flag x y z + S.test a F v n x + S.test a G v n y + S.test a H v n z
  let d := fun s w => S.loss flag (P.pick x s w) (P.pick y s w) (P.pick z s w)
  let g := fun (F : ℕ → Set N) x s w => S.test a F v n (P.pick x s w)
  let b := r*P.out.loss flag x y z + P.out.test a F v n x + P.out.test a G v n y + P.out.test a H v n z
  have hm : m.E d ≤ P.out.loss flag x y z := by
    cases flag
    · exact P.gap_mean h.sound hx hy hz m hi hj hk
    change m.E (fun s w => S.c (P.pick x s w) (P.pick y s w)) ≤ P.tiny x y
    rw [P.pair m hx hy hi hj h.sound.sc]
    exact le_add_of_nonneg_right (P.cost.nonneg hx hy)
  have he : m.E (r • d + g F x + g G y + g H z) ≤ b := by
    unfold g b
    rw [map_add,map_add,map_add,map_smul,smul_eq_mul,
      P.test_mean ha F v n x m hi,P.test_mean ha G v n y m hj,P.test_mean ha H v n z m hk]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hm hr) le_rfl)
        le_rfl) le_rfl
  have ex : ∃ u ∈ S.U, ∃ w ∈ S.U, ∃ t ∈ S.U, A u w t < b + ε/2 := by
    by_contra! hn
    have h₁ := m.mono (f := fun _ _ => b + ε/2) (g := r • d + g F x + g G y + g H z)
      (fun s i hi => hn _ (P.picked hx s hi) _ (P.picked hy s hi) _ (P.picked hz s hi))
    rw [m.const] at h₁
    linarith
  obtain ⟨u,hu,w,hw,t,ht,h₁⟩ := ex
  obtain ⟨i,hī,j,hj,k,hk,h₂⟩ := h.refl.descend _ ha _ _ _ hf hg hh v hv n r hr flag
    u hu w hw t ht _ (half_pos hε)
  have q := h.ages.sub _ ha
  refine ⟨i,hī,j,hj,k,hk,?_⟩
  rw [e.loss (q hī) (q hj) (q hk),e.test ha (q hī),e.test ha (q hj),e.test ha (q hk)]
  unfold A b at h₁
  linarith

end Plan


private lemma aligned_rev {T : Scene} (e : T.aligned x y z) : T.aligned z y x := by
  obtain ⟨a,b,i,j,k⟩ := e
  exact ⟨a,b,k,j,i⟩

private lemma far_rev (h : Sound T) (e : FarTriple T x y z) : FarTriple T z y x := by
  obtain ⟨i,j,k,u,v,r⟩ := e
  refine ⟨k,j,i,v.symm,u.symm,?_⟩
  unfold Scene.gap at *
  rw [h.sc.flip _ k _ j,h.sc.flip _ j _ i,h.sc.flip _ k _ i]
  linarith

private lemma old_aligned (h : Good S) (e : Ext S T)
    (i : x ∈ S.U) (j : y ∈ S.U) (k : z ∈ S.U)
    (r : FarTriple T x y z) : T.aligned x y z :=
  e.align (h.lines.straight _ i _ j _ k r.2.2.2.1 r.2.2.2.2.1
    ((e.gap i j k).symm.trans r.2.2.2.2.2))

private lemma fcauchy {S : Scene} (h : Sound S)
    {u : ℕ → N} (hu : ∀ n, u n ∈ S.U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, S.d (u i) (u j) < ε)
    {φ : ℕ → ℕ} (hm : StrictMono φ) (hx : x ∈ S.U)
    (ht : Tendsto (fun n => S.d (u (φ n)) x) atTop (𝓝 0)) :
    Tendsto (fun n => S.d (u n) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := hc _ (half_pos he)
  obtain ⟨n,hn,h₁⟩ := ((hm.tendsto_atTop.eventually (eventually_ge_atTop k)).and
    (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  filter_upwards [eventually_ge_atTop k] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h.sd.nonneg (hu i) hx)]
  change S.d (u (φ n)) x < ε/2 at h₁
  linarith [h.sd.tri _ (hu i) _ (hu (φ n)) _ hx,hk i hi _ hn]

private lemma from_old {u : ℕ → N} (h : Sound T) (e : Ext S T) (hd : Done S S.U)
    (hu : ∀ n, u n ∈ T.U)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, T.d (u i) (u j) < ε)
    (hf : ∃ᶠ n in atTop, u n ∈ S.U) :
    ∃ x ∈ T.U, Tendsto (fun n => T.d (u n) x) atTop (𝓝 0) := by
  obtain ⟨φ,hm,hφ⟩ := extraction_of_frequently_atTop hf
  obtain ⟨x,hx,ht⟩ := e.done subset_rfl hd (u ∘ φ) hφ (by
    intro ε he
    obtain ⟨k,hk⟩ := hc _ he
    exact ⟨k,fun i hi j hj => hk _ (hi.trans (hm.id_le i)) _ (hj.trans (hm.id_le j))⟩)
  exact ⟨x,e.sub hx,fcauchy h hu hc hm (e.sub hx) ht⟩

private def fixedDraw (S : Scene) (b : N) (hb : b ∈ S.U) : Draw S where
  supp := {b}
  fin := finite_singleton _
  ne := singleton_nonempty _
  sub := singleton_subset_iff.mpr hb
  avg := LinearMap.proj b
  const _ := rfl
  mono h := h _ rfl

namespace Bridge

private structure Request (S : Scene) (a b : N) : Prop where
  good : Good S
  ha : a ∈ S.U
  hb : b ∈ S.U
  ne : a ≠ b
  free : ¬ S.onPair a b

private lemma Request.fresh (h : Request S a b) (t : I) : N.edge a b t ∉ S.U := by
  intro he
  have m := (h.good.lines.edge _ _ _ he).2
  exact h.free ⟨a,b,⟨m,0,(edge_zero ..).symm⟩,m,1,(edge_one ..).symm⟩

private def time (a b x : N) : I := by
  classical
  exact match x with
    | .edge p q t => if p = a ∧ q = b then t else 0
    | _ => 0

private lemma time_new (a b : N) (t) : time a b (.edge a b t) = t := by
  simp [time]

private lemma time_old (h : Request S a b) (hx : x ∈ S.U) : time a b x = 0 := by
  cases x <;> try rfl
  case edge p q t =>
    have hn : ¬ (p = a ∧ q = b) := by
      rintro ⟨hp,hq⟩; subst p; subst q; exact h.fresh t hx
    simp [time,hn]

open scoped Classical in
private def plan (h : Request S a b) (g : Path (S.p a) (S.p b)) : Plan S where
  U := S.U ∪ {x | ∃ t, openI t ∧ x = N.edge a b t}
  sub := subset_union_left
  p x := if x ∈ S.U then S.p x else g (time a b x)
  p0 _ hx := if_pos hx
  seed x := if x ∈ S.U then x else a
  seed_mem x _ := by split; assumption; exact h.ha
  seed0 _ hx := if_pos hx
  t := time a b
  t0 _ hx := time_old h hx
  D := fixedDraw _ _ h.hb
  extra _ _ := 0
  cost := ⟨by intros; rfl,by intros; rfl,by intros; simp⟩
  extra0 _ _ _ _ := rfl
  save x _ := by
    change (time a b x).val * S.c b (.start root) + 0 ≤ _
    rw [add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.good.sound.cap _ h.hb) (time a b x).property.1

variable (h : Request S a b) (g : Path (S.p a) (S.p b))
private abbrev add (h : Request S a b) (g : Path (S.p a) (S.p b)) := (plan h g).out
private lemma ext (h : Request S a b) (g : Path (S.p a) (S.p b)) :
    Next S (add h g) := (plan h g).next h.good.sound

include h g in
private lemma casesU {x} (hx : x ∈ (add h g).U) :
    x ∈ S.U ∨ ∃ t, openI t ∧ x = edge a b t := by
  rcases hx with hx|⟨t,ht,rfl⟩
  · exact Or.inl hx
  exact Or.inr ⟨t,ht,(edge_open a b ht).symm⟩

private lemma mem (t : I) : edge a b t ∈ (add h g).U := by
  rcases endpoints t with rfl|rfl|ht
  · rw [edge_zero]; exact (ext h g).sub h.ha
  · rw [edge_one]; exact (ext h g).sub h.hb
  exact Or.inr ⟨t,ht,edge_open _ _ ht⟩

private lemma atEdge (t : I) (ht : openI t) :
    (plan h g).r (edge a b t) = t.val ∧ (plan h g).seed (edge a b t) = a ∧
    (plan h g).p (edge a b t) = g t := by
  rw [edge_open _ _ ht]
  simp only [Plan.r,plan,time_new,if_neg (h.fresh _),and_self]

private lemma pt (t : I) : (plan h g).p (edge a b t) = g t := by
  rcases endpoints t with rfl|rfl|ht
  · rw [edge_zero,(plan h g).p0 _ h.ha,g.source]
  · rw [edge_one,(plan h g).p0 _ h.hb,g.target]
  exact (atEdge h g _ ht).2.2

private lemma affine {d} (_hd : Semi S.U d) (t : I) {w} (hw : w ∈ S.U) :
    (plan h g).costAvg d (edge a b t) w = (1-t.val)*d a w + t.val*d b w := by
  rw [Plan.at_old _ _ _ hw]
  rcases endpoints t with rfl|rfl|ht
  · rw [edge_zero,Plan.old_mean _ h.ha]; simp
  · rw [edge_one,Plan.old_mean _ h.hb]; simp
  obtain ⟨hr,hs,_⟩ := atEdge h g t ht
  rw [Plan.mean,hr,hs]
  rfl

private lemma ac (t : I) {w} (hw : w ∈ S.U) :
    (add h g).c (edge a b t) w = (1-t.val)*S.c a w + t.val*S.c b w := by
  exact (add_zero _).trans (affine h g h.good.sound.sc t hw)

private lemma length_eq {d} (hd : Semi S.U d) (i j : I) :
    (plan h g).costAvg d (edge a b i) (edge a b j) = d a b * dist i j := by
  have swap := (plan h g).cost_flip (mem h g i) (mem h g j) d hd
  rcases endpoints i with rfl|rfl|hi
  · rw [swap,edge_zero,affine h g hd _ h.ha,hd.self _ h.ha,
      hd.flip _ h.hb _ h.ha,dist_comm,udist_zero]; ring
  · rw [swap,edge_one,affine h g hd _ h.hb,hd.self _ h.hb,dist_comm,udist_one]; ring
  rcases endpoints j with rfl|rfl|hj
  · rw [edge_zero,affine h g hd _ h.ha,hd.self _ h.ha,
      hd.flip _ h.hb _ h.ha,udist_zero]; ring
  · rw [edge_one,affine h g hd _ h.hb,hd.self _ h.hb,udist_one]; ring
  obtain ⟨ri,si,_⟩ := atEdge h g i hi
  obtain ⟨rj,sj,_⟩ := atEdge h g j hj
  rw [Plan.costAvg,ri,rj,si,sj,hd.self _ h.ha,Subtype.dist_eq,Real.dist_eq]
  change _ * 0 + _ * d a b + _ * d b a = _
  rw [hd.flip _ h.hb _ h.ha]
  rcases le_total i.val j.val with he|he
  · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he),
      abs_of_nonpos (sub_nonpos.mpr he)]; ring
  rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he),
    abs_of_nonneg (sub_nonneg.mpr he)]; ring


private lemma bc (hg : IsGeodesic g) (i j : I) :
    (add h g).b (edge a b i) (edge a b j) = S.b a b * dist i j := by
  change max ((plan h g).costAvg S.b _ _) (dist ((plan h g).p _) ((plan h g).p _)) = _
  rw [length_eq h g h.good.sound.sb,pt,pt,hg]
  exact max_eq_left (mul_le_mul_of_nonneg_right (h.good.sound.pb _ h.ha _ h.hb) dist_nonneg)

private lemma cc (i j : I) :
    (add h g).c (edge a b i) (edge a b j) = S.c a b * dist i j :=
  (add_zero _).trans (length_eq h g h.good.sound.sc i j)

private lemma dd (hg : IsGeodesic g) (i j : I) :
    (add h g).d (edge a b i) (edge a b j) = S.d a b * dist i j := by
  unfold Scene.d; rw [bc _ _ hg,cc,add_mul]

private lemma lower (t : I) {w} (hw : w ∈ S.U) :
    min t.val (1-t.val) * S.c a b ≤ (add h g).c (edge a b t) w := by
  rw [ac h g t hw]
  have sc := h.good.sound.sc
  have he := sc.tri _ h.ha _ hw _ h.hb
  rw [sc.flip _ hw _ h.hb] at he
  exact (mul_le_mul_of_nonneg_left he (le_min t.property.1
    (sub_nonneg.mpr t.property.2))).trans (by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) (sc.nonneg h.ha hw))
        (mul_le_mul_of_nonneg_right (min_le_left ..) (sc.nonneg h.hb hw)))

private lemma sound : Sound (add h g) := by
  have he := ext h g
  have hp := h.good.sound.cpos h.ha h.hb h.ne
  have hs {x} (hx : x ∈ S.U) (t) (ht : openI t) : 0 < (add h g).c (edge a b t) x :=
    (mul_pos (lt_min (inside ht).1 (sub_pos.mpr (inside ht).2)) hp).trans_le (lower h g t hx)
  apply (plan h g).score h.good.sound
  intro x hx y hy e
  change (add h g).c x y = 0 at e
  have flip : (add h g).c x y = (add h g).c y x := by
    change (plan h g).costAvg _ x y + 0 = (plan h g).costAvg _ y x + 0
    rw [(plan h g).cost_flip hx hy _ h.good.sound.sc]
  rcases casesU h g hx with hx|⟨i,hi,rfl⟩ <;> rcases casesU h g hy with hy|⟨j,hj,rfl⟩
  · exact h.good.sound.sep _ hx _ hy ((he.c _ hx _ hy).symm.trans e)
  · exact ((hs hx j hj).ne (flip.symm.trans e).symm).elim
  · exact ((hs hy i hi).ne e.symm).elim
  rw [cc] at e
  exact congrArg (edge a b) (dist_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hp.ne'))

private lemma complete (hg : IsGeodesic g) (hd : Done S S.U) :
    Done (add h g) (add h g).U := by
  intro u hu hc
  by_cases hf : ∃ᶠ n in atTop, u n ∈ S.U
  · exact from_old (sound h g) (ext h g).toExt hd hu hc hf
  have ex (n : ℕ) : u n ∉ S.U → ∃ t, u n = edge a b t := by
    intro hn
    obtain ⟨t,_,ht⟩ := (casesU h g (hu n)).resolve_left hn
    exact ⟨t,ht⟩
  choose! t ht using ex
  obtain ⟨i,φ,hm,hφ⟩ := CompactSpace.tendsto_subseq t
  refine ⟨_,mem h g i,fcauchy (sound h g) hu hc hm (mem h g i) ?_⟩
  have hlim := (tendsto_const_nhds (x := S.d a b)).mul (tendsto_iff_dist_tendsto_zero.mp hφ)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [hm.tendsto_atTop.eventually (not_frequently.mp hf)] with n hn
  rw [ht _ hn,dd h g hg]
  rfl

private lemma bar : (add h g).bar a b := Or.inr ⟨mid,mid_open,rfl⟩

private lemma endpointL : (add h g).online a b a := ⟨bar h g,0,(edge_zero ..).symm⟩
private lemma endpointR : (add h g).online a b b := ⟨bar h g,1,(edge_one ..).symm⟩
private lemma along (t : I) : (add h g).online a b (edge a b t) := ⟨bar h g,t,rfl⟩

private lemma only {x} (hx : x ∈ S.U) (he : (add h g).online a b x) : x = a ∨ x = b := by
  obtain ⟨_,t,rfl⟩ := he
  rcases endpoints t with rfl|rfl|ht
  · exact Or.inl (edge_zero ..)
  · exact Or.inr (edge_one ..)
  rw [edge_open _ _ ht] at hx
  exact (h.fresh _ hx).elim

private lemma not_shared {c d x y : N} (hx : S.online c d x) (hy : S.online c d y)
    (h₁ : (add h g).online a b x) (h₂ : (add h g).online a b y) (hn : x ≠ y) : False := by
  rcases only h g (h.good.online_mem hx) h₁ with rfl|rfl <;>
    rcases only h g (h.good.online_mem hy) h₂ with rfl|rfl
  · exact hn rfl
  · exact h.free ⟨c,d,hx,hy⟩
  · exact h.free ⟨c,d,hy,hx⟩
  exact hn rfl

private lemma bar_case {c d} (e : (add h g).bar c d) :
    S.bar c d ∨ (c = a ∧ d = b) := by
  rcases e with he|⟨t,_,he⟩
  · exact Or.inl he
  cases he; exact Or.inr ⟨rfl,rfl⟩

private lemma between_old {x y} (_hx : x ∈ S.U) (_hy : y ∈ S.U) (hn : x ≠ y)
    (ha : x = a ∨ y = a ∨ S.aligned x y a)
    (hb : x = b ∨ y = b ∨ S.aligned x y b) :
    (add h g).online a b x ∧ (add h g).online a b y := by
  have i := endpointL h g
  have j := endpointR h g
  rcases ha with rfl|rfl|⟨p,q,hx₁,hy₁,ha⟩
  · rcases hb with he|rfl|⟨p,q,hx',_,hb⟩
    · exact (h.ne he).elim
    · exact ⟨i,j⟩
    · exact (h.free ⟨p,q,hx',hb⟩).elim
  · rcases hb with rfl|he|⟨p,q,_,hy',hb⟩
    · exact ⟨j,i⟩
    · exact (h.ne he).elim
    exact (h.free ⟨p,q,hy',hb⟩).elim
  rcases hb with rfl|rfl|⟨p',q',hx₂,hy₂,hb⟩
  · exact (h.free ⟨p,q,ha,hx₁⟩).elim
  · exact (h.free ⟨p,q,ha,hy₁⟩).elim
  obtain ⟨rfl,rfl⟩ := h.good.lines.distinct p q p' q' x y hn hx₁ hy₁ hx₂ hy₂
  exact (h.free ⟨p,q,ha,hb⟩).elim


private lemma weighted_zero {p q : ℝ} {t} (ht : openI t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : (1-t.val)*p+t.val*q = 0) : p = 0 ∧ q = 0 := by
  have hu := inside ht
  have hs := sub_pos.mpr hu.2
  exact ⟨(mul_eq_zero.mp (show (1-t.val)*p=0 by
    linarith [mul_nonneg hs.le hp,mul_nonneg hu.1.le hq])).resolve_left hs.ne',
    (mul_eq_zero.mp (show t.val*q = 0 by
      linarith [mul_nonneg hs.le hp,mul_nonneg hu.1.le hq])).resolve_left hu.1.ne'⟩

private lemma mid_case {x z} (hx : x ∈ S.U) (hz : z ∈ S.U) {t} (ht : openI t)
    (he : FarTriple (add h g) x (edge a b t) z) : (add h g).aligned x (edge a b t) z := by
  obtain ⟨i,j,k,n,_,he⟩ := he
  have f := (sound h g).sc
  have hn : x ≠ z := by
    intro e
    subst z
    unfold Scene.gap at he
    linarith [f.self _ i,f.flip _ i _ j,(sound h g).cpos i j n]
  unfold Scene.gap at he
  rw [f.flip _ i _ j,ac h g t hx,ac h g t hz,(ext h g).c _ hx _ hz] at he
  have hh := h.good.sound
  obtain ⟨ea,eb⟩ := weighted_zero ht (hh.gap hx h.ha hz) (hh.gap hx h.hb hz) (by
    unfold Scene.gap
    rw [hh.sc.flip _ hx _ h.ha,hh.sc.flip _ hx _ h.hb]
    linarith)
  have aux (p) (hp : p ∈ S.U) (e : S.gap x p z = 0) :
      x = p ∨ z = p ∨ S.aligned x z p := by
    by_cases i : x = p
    · exact Or.inl i
    by_cases j : z = p
    · exact Or.inr (Or.inl j)
    obtain ⟨u,v,l,m,r⟩ := h.good.lines.straight _ hx _ hp _ hz i (Ne.symm j) e
    exact Or.inr (Or.inr ⟨u,v,l,r,m⟩)
  obtain ⟨p,q⟩ := between_old h g hx hz hn (aux _ h.ha ea) (aux _ h.hb eb)
  exact ⟨a,b,p,along h g _,q⟩

private lemma end_case {y z} (hy : y ∈ S.U) (hz : z ∈ S.U) {t} (ht : openI t)
    (he : FarTriple (add h g) (edge a b t) y z) : (add h g).aligned (edge a b t) y z := by
  obtain ⟨_,_,_,_,hn,he⟩ := he
  unfold Scene.gap at he
  rw [ac h g t hy,ac h g t hz,(ext h g).c _ hy _ hz] at he
  have hh := h.good.sound
  obtain ⟨ea,eb⟩ := weighted_zero ht (hh.gap h.ha hy hz) (hh.gap h.hb hy hz)
    (by unfold Scene.gap; linarith)
  have aux (p) (hp : p ∈ S.U) (e : S.gap p y z = 0) :
      y = p ∨ z = p ∨ S.aligned y z p := by
    by_cases i : y = p
    · exact Or.inl i
    obtain ⟨u,v,l,m,r⟩ := h.good.lines.straight _ hp _ hy _ hz (Ne.symm i) hn e
    exact Or.inr (Or.inr ⟨u,v,m,r,l⟩)
  obtain ⟨p,q⟩ := between_old h g hy hz hn (aux _ h.ha ea) (aux _ h.hb eb)
  exact ⟨a,b,along h g _,p,q⟩

private lemma end_two {x} (hx : x ∈ S.U) (s t : I)
    (he : FarTriple (add h g) x (edge a b s) (edge a b t)) :
    (add h g).aligned x (edge a b s) (edge a b t) := by
  obtain ⟨i,j,k,_,hn,he⟩ := he
  refine ⟨a,b,?_,along h g _,along h g _⟩
  by_cases ha : x = a
  · exact ha.symm ▸ endpointL h g
  by_cases hb : x = b
  · exact hb.symm ▸ endpointR h g
  have f := (sound h g).sc
  unfold Scene.gap at he
  rw [f.flip _ i _ j,f.flip _ i _ k,ac h g s hx,ac h g t hx,cc,
    Subtype.dist_eq,Real.dist_eq] at he
  have hv : s.val ≠ t.val := fun e => hn (congrArg _ (Subtype.ext e))
  rcases lt_or_gt_of_ne hv with hl|hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at he
    have e : S.gap b a x = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hl.ne)
      unfold Scene.gap
      rw [h.good.sound.sc.flip _ h.hb _ h.ha]
      linarith
    obtain ⟨u,v,p,q,_⟩ := h.good.lines.straight _ h.hb _ h.ha _ hx h.ne.symm (Ne.symm ha) e
    exact (h.free ⟨u,v,q,p⟩).elim
  rw [abs_of_pos (sub_pos.mpr hl)] at he
  have e : S.gap a b x = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hl.ne)
    unfold Scene.gap
    linarith
  obtain ⟨u,v,p,q,_⟩ := h.good.lines.straight _ h.ha _ h.hb _ hx h.ne (Ne.symm hb) e
  exact (h.free ⟨u,v,p,q⟩).elim

private lemma mid_two {x} (hx : x ∈ S.U) {s t} (hs : openI s) (ht : openI t)
    (he : FarTriple (add h g) (edge a b s) x (edge a b t)) : False := by
  obtain ⟨_,j,k,_,_,he⟩ := he
  unfold Scene.gap at he
  rw [(sound h g).sc.flip _ j _ k,ac h g s hx,ac h g t hx,cc,
    Subtype.dist_eq,Real.dist_eq] at he
  have f := h.good.sound.sc
  have hp := h.good.sound.cpos h.ha h.hb h.ne
  have hn := f.tri _ h.ha _ hx _ h.hb
  rw [f.flip _ hx _ h.hb] at hn
  have ha : |s.val-t.val| < 2-s.val-t.val := by
    rw [abs_lt]; constructor <;> linarith [(inside hs).2,(inside ht).2]
  have hb : |s.val-t.val| < s.val+t.val := by
    rw [abs_lt]; constructor <;> linarith [(inside hs).1,(inside ht).1]
  have hv := mul_le_mul_of_nonneg_right hn (abs_nonneg (s.val-t.val))
  rcases (f.nonneg h.ha hx).eq_or_lt with e|e
  · linarith [mul_lt_mul_of_pos_left hb (show 0 < S.c b x by linarith),
      mul_le_mul_of_nonneg_left ha.le (f.nonneg h.ha hx)]
  linarith [mul_lt_mul_of_pos_left ha e,mul_le_mul_of_nonneg_left hb.le (f.nonneg h.hb hx)]

private lemma all_cases {x y z} (he : FarTriple (add h g) x y z) : (add h g).aligned x y z := by
  have s := sound h g
  have i := he.1
  have j := he.2.1
  have k := he.2.2.1
  rcases casesU h g i with hx|⟨u,hu,rfl⟩ <;>
    rcases casesU h g j with hy|⟨v,hv,rfl⟩ <;>
    rcases casesU h g k with hz|⟨w,hw,rfl⟩
  · exact old_aligned h.good (ext h g).toExt hx hy hz he
  · exact aligned_rev (end_case h g hy hx hw (far_rev s he))
  · exact mid_case h g hx hz hv he
  · exact end_two h g hx _ _ he
  · exact end_case h g hy hz hu he
  · exact (mid_two h g hy hu hw he).elim
  · exact aligned_rev (end_two h g hz _ _ (far_rev s he))
  exact ⟨a,b,along h g _,along h g _,along h g _⟩


private lemma lines (hg : IsGeodesic g) : Lines (add h g) := by
  have e := ext h g
  have fresh {y : N} := e.earlier (y := y) h.good (bar h g) (h.fresh mid)
  constructor
  · intro c d t ht
    rcases ht with ht|⟨s,hs,eq⟩
    · have hk := h.good.lines.edge _ _ _ ht
      exact ⟨hk.1,e.sub hk.2⟩
    cases eq; exact ⟨hs,bar h g⟩
  · intro c d i
    rcases bar_case h g i with j|⟨hca,hdb⟩
    · rw [e.old h.good.ages j,e.old h.good.ages j]; exact h.good.lines.born _ _ j
    subst c; subst d
    exact ⟨h.ne,(fresh (y := a)).mpr h.ha,(fresh (y := b)).mpr h.hb⟩
  · intro c d i t ht
    rcases bar_case h g i with j|⟨hca,hdb⟩
    · obtain ⟨l,k⟩ := h.good.lines.whole _ _ j _ ht
      exact ⟨e.sub l,by rw [e.age _ l,e.age _ j,k]⟩
    subst c; subst d
    have k : N.edge a b t ∈ (add h g).U := Or.inr ⟨t,ht,rfl⟩
    exact ⟨k,(e.top _ k (h.fresh _)).trans (e.top _ i (h.fresh _)).symm⟩
  · intro c d i u v
    rcases bar_case h g i with j|⟨hca,hdb⟩
    · have hu := h.good.mem_edge j u
      have hv := h.good.mem_edge j v
      rw [e.b _ hu _ hv,e.c _ hu _ hv,e.b _ (h.good.left j) _ (h.good.right j),
        e.c _ (h.good.left j) _ (h.good.right j)]
      exact h.good.lines.speed _ _ j u v
    subst c; subst d
    rw [e.b _ h.ha _ h.hb,e.c _ h.ha _ h.hb]
    exact ⟨bc h g hg _ _,cc h g _ _⟩
  · intro c d i t ht w _ ow
    rcases bar_case h g i with j|⟨hca,hdb⟩
    · rw [e.old h.good.ages j] at ow
      have hw := h.good.ages.sub _ j ow.1
      rw [e.c _ (h.good.mem_edge j t) _ hw,e.c _ (h.good.left j) _ (h.good.right j)]
      exact h.good.lines.apart _ _ j t ht w hw ow
    subst c; subst d
    rw [e.c _ h.ha _ h.hb]
    exact lower h g t ((e.earlier h.good (bar h g) (h.fresh mid)).mp ow)
  · intro c d u v x y hn i j k l
    rcases bar_case h g i.1 with p|⟨rfl,rfl⟩ <;>
      rcases bar_case h g k.1 with q|⟨e₁,e₂⟩
    · exact h.good.lines.distinct _ _ _ _ x y hn ⟨p,i.2⟩ ⟨p,j.2⟩ ⟨q,k.2⟩ ⟨q,l.2⟩
    · subst u; subst v
      exact (not_shared h g ⟨p,i.2⟩ ⟨p,j.2⟩ k l hn).elim
    · exact (not_shared h g ⟨q,k.2⟩ ⟨q,l.2⟩ i j hn).elim
    exact ⟨e₁.symm,e₂.symm⟩
  exact fun _ hx _ hy _ hz hn hm he => all_cases h g ⟨hx,hy,hz,hn,hm,he⟩

end Bridge

private lemma bridge (S : Scene) (hs : Good S) (hd : Done S S.U) (a : N) (ha : a ∈ S.U)
    (b : N) (hb : b ∈ S.U) (hn : a ≠ b) (hf : ¬ S.onPair a b) :
    ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U := by
  have h : Bridge.Request S a b := ⟨hs,ha,hb,hn,hf⟩
  obtain ⟨g,hg⟩ := Tiling.straight (S.p a) (S.p b)
  have e := Bridge.ext h g
  have s := Bridge.sound h g
  refine ⟨Bridge.add h g,⟨s,e.ages hs (Bridge.complete h g hg hd) ?_,
    Bridge.lines h g hg,e.old_cones hs ?_ ?_,(Bridge.plan h g).reflects hs s⟩,e.toExt,
    fun k => h.fresh mid (k (Bridge.bar h g))⟩
  · rintro u (hu|⟨_,_,he⟩) hn
    · exact (hn hu).elim
    cases he
  · rintro _ _ _ (i|⟨_,_,he⟩)
    · exact i
    cases he
  rintro _ _ _ _ (i|⟨_,_,he⟩)
  · exact i
  cases he


namespace Cone

private def L : N := .start (Tiling.put mid root)
private def R : N := .start (Tiling.put 0 (Tiling.put mid root))
private def O : N := .start root

private lemma markers {T : Scene} :
    ¬ T.aligned O L R := by
  have hm : Tiling.put mid root ≠ root := by
    intro he
    have heq := congrArg (fun b : B => b.raw 0) he
    change (Tiling.put mid root).raw 0 = root.raw 0 at heq
    rw [Tiling.put_raw _ _ mid_open.2] at heq
    have hr : root.raw = Tiling.emptyRay := Tiling.fixed (fun _ => zero_ne_one)
    rw [hr] at heq
    exact mid_open.1 heq
  have h₀ : Tiling.put 0 root = root := by
    apply Tiling.base_ext
    rw [Tiling.put_raw _ _ zero_ne_one]
    have hr : root.raw = Tiling.emptyRay := Tiling.fixed (fun _ => zero_ne_one)
    rw [hr]
    funext i; cases i <;> rfl
  have h₁ : Tiling.put 0 (Tiling.put mid root) ≠ root := by
    intro he
    have e := congrArg Tiling.Base.raw (he.trans h₀.symm)
    rw [Tiling.put_raw _ _ zero_ne_one,Tiling.put_raw _ _ zero_ne_one] at e
    exact hm (Tiling.base_ext (congrArg Tiling.drop e))
  have h₂ : Tiling.put mid root ≠ Tiling.put 0 (Tiling.put mid root) := by
    intro he
    have e := congrArg Tiling.Base.raw he
    rw [Tiling.put_raw _ _ mid_open.2,Tiling.put_raw _ _ zero_ne_one] at e
    exact mid_open.1 (congrFun e 0)
  have he : O ≠ L := fun e => hm (N.start.inj e.symm)
  have hf : O ≠ R := fun e => h₁ (N.start.inj e.symm)
  have hg : L ≠ R := fun e => h₂ (N.start.inj e)
  have ends (a b x) (hx : T.online a b (.start x)) :
      N.start x = a ∨ N.start x = b := by
    obtain ⟨_,t,ht⟩ := hx
    rcases endpoints t with rfl|rfl|ht'
    · exact Or.inl (ht.trans (edge_zero ..))
    · exact Or.inr (ht.trans (edge_one ..))
    rw [edge_open _ _ ht'] at ht
    cases ht
  rintro ⟨a,b,h₃,h₄,h₅⟩
  have e : O = a ∨ O = b := ends _ _ _ h₃
  have i : L = a ∨ L = b := ends _ _ _ h₄
  have j : R = a ∨ R = b := ends _ _ _ h₅
  grind

private structure Request (S : Scene) (a : N) (k : ℕ) : Prop where
  h : Good S
  ha : a ∈ S.U
  fresh : key a k ∉ S.U

variable {k : ℕ}

private def η (k : ℕ) := err k / 32
private lemma ηpos (k : ℕ) : 0 < η k := by unfold η err; positivity
private lemma ηle (k : ℕ) : η k ≤ 1/32 := by
  have e : err k ≤ 1 := (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by simp)
  unfold η; linarith

private lemma memberO (h : Good S) : O ∈ S.U := h.sound.base _
private lemma memberL (h : Good S) : L ∈ S.U := h.sound.base _
private lemma memberR (h : Good S) : R ∈ S.U := h.sound.base _

variable (H : Request S a k)
private def bias (H : Request S a k) : Draw S where
  supp := {a,O,L,R}
  fin := by simp
  ne := ⟨a,by simp⟩
  sub := insert_subset H.ha (insert_subset (memberO H.h)
    (insert_subset (memberL H.h) (singleton_subset_iff.mpr (memberR H.h))))
  avg :=
    { toFun := fun f => (1-3*η k)*f a + η k*(f O + f L + f R)
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  const v := by
    change (1-3*η k)*v + η k*(v+v+v)=v
    ring
  mono := by
    intro f g he
    change (1-3*η k)*f a + η k*(f O + f L + f R) ≤ (1-3*η k)*g a + η k*(g O + g L + g R)
    exact add_le_add (mul_le_mul_of_nonneg_left (he a (by simp)) (by linarith [ηle k]))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (he O (by simp)) (he L (by simp)))
        (he R (by simp))) (ηpos k).le)

private lemma bias_bound (f : N → ℝ) (hn : 0 ≤ f a)
    (hb : ∀ x ∈ S.U, f x ≤ 4) : (bias H).avg f ≤ f a + 12*η k := by
  change (1-3*η k)*f a + η k*(f O + f L + f R) ≤ _
  have hp := ηpos k
  linarith [mul_nonneg hp.le hn,mul_le_mul_of_nonneg_left (hb O (memberO H.h)) hp.le,
    mul_le_mul_of_nonneg_left (hb L (memberL H.h)) hp.le,
    mul_le_mul_of_nonneg_left (hb R (memberR H.h)) hp.le]

private lemma strict_avg {f : N → ℝ} (hn : ∀ x ∈ S.U, 0 ≤ f x)
    (he : (bias H).avg f = 0) : f O = 0 ∧ f L = 0 ∧ f R = 0 := by
  change (1-3*η k)*f a + η k*(f O + f L + f R) = 0 at he
  have hp := ηpos k
  have h₀ := mul_nonneg (by linarith [ηle k] : 0 ≤ 1-3*η k) (hn _ H.ha)
  have x := hn _ (memberO H.h)
  have y := hn _ (memberL H.h)
  have z := hn _ (memberR H.h)
  have hk : f O + f L + f R ≤ 0 := le_of_not_gt fun h => by linarith [mul_pos hp h]
  exact ⟨by linarith,by linarith,by linarith⟩

private def Fresh (S : Scene) (a : N) (k : ℕ) (x : N) : Prop :=
  (∃ z, x = N.tip a k z) ∨ (∃ y ∈ S.U, ∃ t, openI t ∧ x = N.side a k y t)

private def points (S : Scene) (a : N) (k : ℕ) := S.U ∪ {x | Fresh S a k x}

private lemma fresh (H : Request S a k) (hx : Fresh S a k x) : x ∉ S.U := by
  rintro h
  rcases hx with ⟨z,rfl⟩|⟨y,_,t,_,rfl⟩
  · exact H.fresh (H.h.cones.tips _ _ _ h)
  exact H.fresh (H.h.cones.sides _ _ _ _ h)

private def source : N → N
  | .tip _ _ z => .start z
  | .side _ _ x _ => x
  | x => x

private def param : N → I
  | .tip _ _ _ => 1
  | .side _ _ _ t => t
  | _ => 0

open scoped Classical in
private def foot (S : Scene) (x : N) := if x ∈ S.U then x else source x
open scoped Classical in
private def time (S : Scene) (x : N) : I := if x ∈ S.U then 0 else param x

private lemma foot_old (h : x ∈ S.U) : foot S x = x := if_pos h
private lemma time_old (h : x ∈ S.U) : time S x = 0 := if_pos h
private lemma foot_new (h : x ∉ S.U) : foot S x = source x := if_neg h
private lemma time_new (h : x ∉ S.U) : time S x = param x := if_neg h

include H in
private lemma foot_mem (hx : x ∈ points S a k) : foot S x ∈ S.U := by
  rcases hx with hx|hx
  · rwa [foot_old hx]
  rw [foot_new (fresh H hx)]
  rcases hx with ⟨_,rfl⟩|⟨_,hy,_,_,rfl⟩
  · exact H.h.sound.base _
  exact hy

private lemma nonzero (H : Request S a k) (hx : Fresh S a k x) : 0 < (time S x).val := by
  rw [time_new (fresh H hx)]
  rcases hx with ⟨z,rfl⟩|⟨_,_,_,ht,rfl⟩
  · exact one_pos
  exact (inside ht).1


private def coneD (r s d : ℝ) := 5*|r-s| + min r s * d

private lemma cone_nonneg {r s d} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ coneD r s d := add_nonneg (by positivity) (mul_nonneg (le_min hr hs) hd)

private lemma cone_flip (r s d) : coneD r s d = coneD s r d :=
  by unfold coneD; rw [abs_sub_comm r s,min_comm]

private lemma cone_tri {r s t x y z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 5) (h : z ≤ x+y) :
    coneD r t z ≤ coneD r s x + coneD s t y := by
  unfold coneD
  by_cases k : s ≤ min r t
  · obtain ⟨h₁,h₂⟩ := le_min_iff.mp k
    rw [min_eq_right h₁,min_eq_left h₂,abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonpos (sub_nonpos.mpr h₂)]
    have e := mul_le_mul_of_nonneg_left h hs
    have e' := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr k)
    rcases le_total r t with hrt|hrt
    · rw [min_eq_left hrt, abs_of_nonpos (sub_nonpos.mpr hrt)] at *
      linarith
    rw [min_eq_right hrt, abs_of_nonneg (sub_nonneg.mpr hrt)] at *
    linarith
  have k' := (not_le.mp k).le
  have l : min r t ≤ min r s := le_min (min_le_left ..) k'
  have m : min r t ≤ min s t := le_min k' (min_le_right ..)
  linarith [mul_le_mul_of_nonneg_right l hx,mul_le_mul_of_nonneg_right m hy,
    mul_le_mul_of_nonneg_left h (le_min hr ht),abs_sub_le r s t]

private def arm (t : I) := min t.val (1-t.val)
private lemma arm_nn (t) : 0 ≤ arm t :=
  le_min t.property.1 (sub_nonneg.mpr t.property.2)

private def base (S : Scene) (x : N) := S.p (foot S x)
private def d₀ (S : Scene) (x y : N) :=
  coneD (time S x).val (time S y).val (dist (base S x) (base S y)) +
  coneD (arm (time S x)) (arm (time S y)) (S.d (foot S x) (foot S y))

include H in
private lemma semi : Semi (points S a k) (d₀ S) := by
  constructor
  · intro x hx
    simp [d₀,coneD,H.h.sound.sd.self _ (foot_mem H hx)]
  · intro x hx y hy
    rw [d₀,d₀,cone_flip,cone_flip (arm (time S x)),dist_comm,
      H.h.sound.sd.flip _ (foot_mem H hx) _ (foot_mem H hy)]
  intro x hx y hy z hz
  have i := foot_mem H hx
  have j := foot_mem H hy
  have l := foot_mem H hz
  have h₁ := cone_tri (time S x).property.1 (time S y).property.1 (time S z).property.1
    dist_nonneg dist_nonneg ((diam (base S x) (base S z)).trans (by norm_num))
    (dist_triangle _ (base S y) _)
  have hm : S.d (foot S x) (foot S z) ≤ 5 := by
    unfold Scene.d; linarith [H.h.sound.small _ i _ l,H.h.sound.cmax i l]
  have h₂ := cone_tri (arm_nn (time S x)) (arm_nn (time S y)) (arm_nn (time S z))
    (H.h.sound.sd.nonneg i j) (H.h.sound.sd.nonneg j l) hm (H.h.sound.sd.tri _ i _ j _ l)
  unfold d₀
  linarith

private lemma d_old {w} (x) (hw : w ∈ S.U) :
    d₀ S x w = 5*(time S x).val + 5*arm (time S x) := by
  have h₁ := (time S x).property.1
  simp [d₀,time_old hw,coneD,arm, min_eq_right h₁,
    abs_of_nonneg h₁,le_min h₁ (sub_nonneg.mpr (time S x).property.2)]

include H in
private lemma d_pos {x y} (hx : Fresh S a k x) (hy : y ∈ points S a k) (hn : x ≠ y) :
    0 < d₀ S x y := by
  have hp := nonzero H hx
  rcases hy with hy|hy
  · rw [d_old _ hy]
    linarith [arm_nn (time S x)]
  have hq := nonzero H hy
  have h₁ := cone_nonneg hp.le hq.le (dist_nonneg (x := base S x) (y := base S y))
  have fx := foot_mem H (Or.inr hx)
  have fy := foot_mem H (Or.inr hy)
  have h₂ := cone_nonneg (arm_nn (time S x)) (arm_nn (time S y)) (H.h.sound.sd.nonneg fx fy)
  by_contra! he
  unfold d₀ at he
  have he₁ : coneD (time S x).val (time S y).val (dist (base S x) (base S y)) = 0 := by linarith
  unfold coneD at he₁
  have hpq := lt_min hp hq
  have hu := mul_nonneg hpq.le (dist_nonneg (x := base S x) (y := base S y))
  have ht : time S x = time S y := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp
    (by linarith [abs_nonneg ((time S x).val - (time S y).val)])))
  have hb : base S x = base S y := dist_eq_zero.mp
    ((mul_eq_zero.mp (show min (time S x).val (time S y).val * dist (base S x) (base S y) = 0 by
      linarith [abs_nonneg ((time S x).val - (time S y).val)])).resolve_left hpq.ne')
  have he₂ : arm (time S x) * S.d (foot S x) (foot S y) = 0 := by
    have hz : coneD (arm (time S x)) (arm (time S y)) (S.d (foot S x) (foot S y)) = 0 :=
      by linarith
    simpa only [← ht,coneD,min_self,sub_self,abs_zero,mul_zero,zero_add] using hz
  unfold base at hb
  rw [time_new (fresh H hx),time_new (fresh H hy)] at ht
  rw [time_new (fresh H hx),foot_new (fresh H hx),foot_new (fresh H hy)] at he₂
  rw [foot_new (fresh H hx),foot_new (fresh H hy)] at hb
  rcases hx with ⟨z,rfl⟩|⟨i,hi,t,ht',rfl⟩ <;>
    rcases hy with ⟨w,rfl⟩|⟨j,hj,u,hu',rfl⟩
  · simp only [source,H.h.sound.retract] at hb
    exact hn (congrArg _ hb)
  · exact hu'.2 ht.symm
  · exact ht'.2 ht
  change t = u at ht
  have hn' := lt_min (inside ht').1 (sub_pos.mpr (inside ht').2)
  have e : i = j := H.h.sound.eq hi hj ((mul_eq_zero.mp he₂).resolve_left hn'.ne')
  subst j; subst u; contradiction


private def fee (S : Scene) (k : ℕ) (x y) := (η k/10)*squash (d₀ S x y)

private lemma squash_le {x : ℝ} (hx : 0 ≤ x) : squash x ≤ x :=
  div_le_self hx (by linarith)

include H in
private lemma fee_semi : Semi (points S a k) (fee S k) := by
  have h := semi H
  constructor
  · intro x hx; simp [fee,h.self _ hx,squash]
  · intro x hx y hy; unfold fee; rw [h.flip _ hx _ hy]
  · intro x hx y hy z hz
    unfold fee
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((squash_mono (h.nonneg hx hz) (h.tri _ hx _ hy _ hz)).trans
        (squash_sub (h.nonneg hx hy) (h.nonneg hy hz))) (by linarith [ηpos k])

private lemma fee_old {x y} (hx : x ∈ S.U) (hy : y ∈ S.U) : fee S k x y = 0 := by
  simp [fee,d_old _ hy,time_old hx,arm,squash]

private lemma fee_max {x y} (hy : y ∈ S.U) :
    fee S k x y ≤ (time S x).val * η k := by
  unfold fee
  rw [d_old _ hy]
  have hb := squash_le (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5)
    (time S x).property.1) (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (arm_nn (time S x))))
  have he : arm (time S x) ≤ (time S x).val := min_le_left ..
  linarith [mul_le_mul_of_nonneg_left hb (ηpos k).le,
    mul_le_mul_of_nonneg_left he (ηpos k).le]

private def plan (H : Request S a k) : Plan S where
  U := points S a k
  sub := subset_union_left
  p := base S
  p0 _ hx := congrArg _ (foot_old hx)
  seed := foot S
  seed_mem _ hx := foot_mem H hx
  seed0 _ hx := foot_old hx
  t := time S
  t0 _ hx := time_old hx
  D := bias H
  extra := fee S k
  cost := fee_semi H
  extra0 _ hx _ hy := fee_old hx hy
  save x _ := by
    have h := H.h.sound
    have m (b : B) : S.c (.start b) O ≤ 1 := by
      unfold O
      rw [h.initc]
      exact (squash_lt dist_nonneg).le
    have hb : (bias H).avg (fun z => S.c z O) ≤ 2-η k := by
      change (1-3*η k)*S.c a O + η k*(S.c O O + S.c L O + S.c R O) ≤ _
      have hp : 0 ≤ 1-3*η k := by linarith [ηle k]
      have hn : S.c O O + S.c L O + S.c R O ≤ 3 :=
        by linarith [show S.c O O ≤ 1 from m _,show S.c L O ≤ 1 from m _,
          show S.c R O ≤ 1 from m _]
      linarith [mul_le_mul_of_nonneg_left (show S.c a O ≤ 2 from h.cap a H.ha) hp,ηpos k,
        mul_le_mul_of_nonneg_left hn (ηpos k).le]
    change (time S x).val * (bias H).avg (fun z => S.c z O) + fee S k x O ≤ _
    linarith [mul_le_mul_of_nonneg_left hb (time S x).property.1,
      fee_max (k := k) (x := x) (memberO H.h)]

private abbrev out (H : Request S a k) := (plan H).out
private lemma ext : Next S (out H) := (plan H).next H.h.sound

include H in
private lemma fresh_pos (hx : Fresh S a k x) (hy : y ∈ points S a k) (hn : x ≠ y) :
    0 < fee S k x y := by
  have he := d_pos H hx hy hn
  have hp := ηpos k
  unfold fee squash
  positivity

private lemma sound : Sound (out H) := by
  apply (plan H).score H.h.sound
  intro x hx y hy he
  by_contra hn
  have hm := ((plan H).semi H.h.sound.sc).nonneg hx hy
  change (plan H).costAvg S.c x y + fee S k x y = 0 at he
  rcases (show x ∈ points S a k from hx) with i|i
  · rcases (show y ∈ points S a k from hy) with j|j
    · exact hn (H.h.sound.sep _ i _ j (((ext H).c _ i _ j).symm.trans he))
    · linarith [fresh_pos H j hx (Ne.symm hn),(fee_semi H).flip _ hx _ hy]
  · linarith [fresh_pos H i hy hn]

include H in
private lemma strict {x y z} (hx : x ∈ points S a k) (hy : y ∈ points S a k)
    (hz : z ∈ points S a k) (hi : 0 < d₀ S x y) (hj : 0 < d₀ S y z) :
    0 < (out H).gap x y z := by
  have h := semi H
  have hh := (squash_mono (h.nonneg hx hz) (h.tri _ hx _ hy _ hz)).trans_lt
    (squash_strict hi hj)
  have h₁ := mul_lt_mul_of_pos_left hh (by linarith [ηpos k] : 0 < η k/10)
  have h₂ := ((plan H).semi H.h.sound.sc).tri _ hx _ hy _ hz
  change 0 < ((plan H).costAvg S.c x y + fee S k x y) +
    ((plan H).costAvg S.c y z + fee S k y z) - ((plan H).costAvg S.c x z + fee S k x z)
  unfold fee
  linarith

private lemma to_old {w} (hw : w ∈ S.U) (x) :
    (out H).c x w = (1-(time S x).val)*S.c (foot S x) w +
      (time S x).val*(bias H).avg (fun v => S.c v w) + fee S k x w := by
  change (plan H).costAvg _ _ _ + _ = _
  rw [Plan.at_old _ _ _ hw]
  rfl

include H in
private lemma no_end (hx : Fresh S a k x) (hy : y ∈ S.U) (hz : z ∈ S.U)
    (hn : y ≠ z) (he : (out H).gap x y z = 0) : False := by
  have i := H.h.sound
  have f := foot_mem H (Or.inr hx)
  have hc := i.gap f hy hz
  let G := fun v => S.gap v y z
  have hg (v) (hv : v ∈ S.U) : 0 ≤ G v := i.gap hv hy hz
  have hh : 0 ≤ (bias H).avg G :=
    ((bias H).const 0).symm.trans_le ((bias H).mono (fun t ht => hg _ ((bias H).sub ht)))
  have hav : (bias H).avg G = (bias H).avg (fun v => S.c v y) +
      S.c y z - (bias H).avg (fun v => S.c v z) := by
    change (bias H).avg ((fun v => S.c v y) + (fun _ => S.c y z) - fun v => S.c v z) = _
    rw [map_sub,map_add,Draw.const]
  have eq : fee S k x y = fee S k x z := by unfold fee; rw [d_old _ hy,d_old _ hz]
  unfold Scene.gap at he
  rw [(ext H).c _ hy _ hz,to_old _ hy,to_old _ hz,eq] at he
  have ht := nonzero H hx
  have hl := mul_nonneg (sub_nonneg.mpr (time S x).property.2) hc
  unfold Scene.gap at hl
  have he' : (bias H).avg G = 0 := le_antisymm (le_of_not_gt fun hv => by
    have hp := mul_pos ht hv
    rw [hav] at hp
    linarith) hh
  obtain ⟨h₁,h₂,h₃⟩ := strict_avg H hg he'
  -- Every possible replacement would have to line up with the same pair.
  have aux (v) (hv : v ∈ S.U) (he : G v = 0) :
      v = y ∨ S.aligned y z v := by
    by_cases hn' : v = y
    · exact Or.inl hn'
    obtain ⟨c,d,hv',hy',hz'⟩ := H.h.lines.straight _ hv _ hy _ hz hn' hn he
    exact Or.inr ⟨c,d,hy',hz',hv'⟩
  have ho := aux O (memberO H.h) h₁
  have hl' := aux L (memberL H.h) h₂
  have hr := aux R (memberR H.h) h₃
  have existsLine : S.aligned y z O ∨ S.aligned y z L ∨ S.aligned y z R := by
    rcases ho with ho|ho
    · rcases hl' with hl'|hl'
      · rcases hr with hr|hr
        · exfalso
          have e : O = L := ho.trans hl'.symm
          have em : root = Tiling.put mid root := N.start.inj e
          have h₀ : root.raw = Tiling.emptyRay := Tiling.fixed (fun _ => zero_ne_one)
          have eq := congrArg Tiling.Base.raw em
          rw [Tiling.put_raw _ _ mid_open.2,h₀] at eq
          exact mid_open.1 (congrFun eq.symm 0)
        exact Or.inr (Or.inr hr)
      exact Or.inr (Or.inl hl')
    exact Or.inl ho
  have pair : S.onPair y z := by
    rcases existsLine with ⟨a,b,i,j,_⟩|⟨a,b,i,j,_⟩|⟨a,b,i,j,_⟩ <;> exact ⟨a,b,i,j⟩
  obtain ⟨c,d,iy,iz⟩ := pair
  have onLine (v) (h : v = y ∨ S.aligned y z v) : S.online c d v := by
    rcases h with rfl|⟨p,q,iy',iz',iv⟩
    · exact iy
    obtain ⟨rfl,rfl⟩ := H.h.lines.distinct _ _ _ _ _ _ hn iy iz iy' iz'
    exact iv
  exact markers (T := S) ⟨c,d,onLine _ ho,onLine _ hl',onLine _ hr⟩


private lemma straight {x y z} (he : FarTriple (out H) x y z) :
    (out H).aligned x y z := by
  have copy := he
  obtain ⟨hx,hy,hz,hn,hm,hg⟩ := copy
  have flip := (semi H).flip
  rcases (show y ∈ points S a k from hy) with j|j
  · rcases (show x ∈ points S a k from hx) with i|i
    · rcases (show z ∈ points S a k from hz) with l|l
      · exact old_aligned H.h (ext H).toExt i j l he
      exact (no_end H l j i hn.symm (far_rev (sound H) he).2.2.2.2.2).elim
    rcases (show z ∈ points S a k from hz) with l|l
    · exact (no_end H i j l hm hg).elim
    exact ((strict H hx hy hz (d_pos H i hy hn)
      ((d_pos H l hy hm.symm).trans_eq (flip _ hz _ hy))).ne' hg).elim
  exact ((strict H hx hy hz ((d_pos H j hx hn.symm).trans_eq (flip _ hy _ hx))
    (d_pos H j hz hm)).ne' hg).elim

private lemma action (hx : x ∈ S.U) (t : I) :
    (out H).run a k t x ∈ (out H).U ∧
    time S ((out H).run a k t x) = t ∧
    (out H).p ((out H).run a k t x) = S.p x ∧
    (t ≠ 1 → foot S ((out H).run a k t x) = x) := by
  rw [(ext H).run _ _ _ hx]
  change _ ∧ _ ∧ S.p (foot S _) = _ ∧ _
  rcases endpoints t with rfl|rfl|ht
  · simp [Scene.run,time_old hx,foot_old hx,(ext H).sub hx]
  · have i : Fresh S a k (.tip a k (S.p x)) := Or.inl ⟨_,rfl⟩
    simp only [Scene.run,one_ne_zero,↓reduceIte]
    exact ⟨Or.inr i,time_new (fresh H i),by rw [foot_new (fresh H i)]; exact H.h.sound.retract _,
      fun h => (h rfl).elim⟩
  have i : Fresh S a k (.side a k x t) := Or.inr ⟨x,hx,t,ht,rfl⟩
  simp only [Scene.run,ht.1,ht.2,↓reduceIte]
  exact ⟨Or.inr i,time_new (fresh H i),congrArg S.p (foot_new (fresh H i)),
    fun _ => foot_new (fresh H i)⟩

private lemma coeff (t u : I) : 0 ≤ 1-max t.val u.val :=
  sub_nonneg.mpr (max_le t.property.2 u.property.2)

private lemma avg {d} (hd : Semi S.U d) (hm : ∀ x ∈ S.U, ∀ y ∈ S.U, d x y ≤ 4)
    (hx : x ∈ points S a k) (hy : y ∈ points S a k) :
    let t := time S x
    let u := time S y
    let w := (1-max t.val u.val)*d (foot S x) (foot S y)
    w ≤ (plan H).costAvg d x y ∧ (plan H).costAvg d x y ≤ w + 4 * dist t u := by
  have h₁ := foot_mem H hx
  have h₂ := foot_mem H hy
  have aux (f : N → ℝ) (hf : ∀ x ∈ S.U, 0 ≤ f x ∧ f x ≤ 4) :
      0 ≤ (bias H).avg f ∧ (bias H).avg f ≤ 4 := by
    constructor
    · rw [← (bias H).const 0]
      exact (bias H).mono fun v hv => (hf _ ((bias H).sub hv)).1
    rw [← (bias H).const 4]
    exact (bias H).mono fun v hv => (hf _ ((bias H).sub hv)).2
  obtain ⟨i,j⟩ := aux (fun v => d (foot S x) v)
    (fun _ h => ⟨hd.nonneg h₁ h,hm _ h₁ _ h⟩)
  obtain ⟨l,m⟩ := aux (fun v => d v (foot S y))
    (fun _ h => ⟨hd.nonneg h h₂,hm _ h _ h₂⟩)
  dsimp only
  let r := (time S x).val
  let s := (time S y).val
  let w := (1-max r s)*d (foot S x) (foot S y)
  let p := (bias H).avg (fun v => d (foot S x) v)
  let q := (bias H).avg (fun v => d v (foot S y))
  rw [Subtype.dist_eq,Real.dist_eq]
  change w ≤ w + max (s-r) 0*p + max (r-s) 0*q ∧
    w + max (s-r) 0*p + max (r-s) 0*q ≤ w + 4*|r-s|
  rcases le_total r s with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h),zero_mul,add_zero]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) i),
      add_le_add_right (by simpa [mul_comm,neg_sub] using
        mul_le_mul_of_nonneg_left j (sub_nonneg.mpr h)) w⟩
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h),zero_mul,add_zero]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) l),
    add_le_add_right (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_left m (sub_nonneg.mpr h)) w⟩


private lemma arm_lip (t u : I) : |arm t - arm u| ≤ |t.val-u.val| := by
  have a := le_abs_self (t.val-u.val)
  have b := neg_le_abs (t.val-u.val)
  unfold arm
  rw [abs_le]
  rcases le_total t.val (1-t.val) with h|h <;>
    rcases le_total u.val (1-u.val) with j|j <;>
    first | rw [min_eq_left h,min_eq_left j] | rw [min_eq_left h,min_eq_right j] |
      rw [min_eq_right h,min_eq_left j] | rw [min_eq_right h,min_eq_right j]
  all_goals constructor <;> linarith

include H in
private lemma fee_bound (hx : x ∈ points S a k) (hy : y ∈ points S a k) :
    0 ≤ fee S k x y ∧ fee S k x y ≤
      10 * dist (time S x) (time S y) + dist (base S x) (base S y) +
        (1-max (time S x).val (time S y).val) * S.d (foot S x) (foot S y) := by
  have hn := (semi H).nonneg hx hy
  have hp := (fee_semi H).nonneg hx hy
  refine ⟨hp,le_trans (b := d₀ S x y) ?_ ?_⟩
  · unfold fee
    exact (mul_le_mul_of_nonneg_left (squash_le hn) (by linarith [ηpos k])).trans
      (mul_le_of_le_one_left hn (by linarith [ηle k]))
  have hm (t u : I) : min (arm t) (arm u) ≤ 1 - max t.val u.val := by
    rcases le_total t.val u.val with h|h
    · rw [max_eq_right h]; exact (min_le_right _ _).trans (min_le_right ..)
    rw [max_eq_left h]; exact (min_le_left _ _).trans (min_le_right ..)
  have i := mul_le_mul_of_nonneg_right (hm (time S x) (time S y))
    (H.h.sound.sd.nonneg (foot_mem H hx) (foot_mem H hy))
  have j := mul_le_of_le_one_left (dist_nonneg (x := base S x) (y := base S y))
    ((min_le_left (time S x).val (time S y).val).trans (time S x).property.2)
  rw [Subtype.dist_eq, Real.dist_eq]
  unfold d₀ coneD
  linarith [arm_lip (time S x) (time S y)]

private lemma bounds (hx : x ∈ points S a k) (hy : y ∈ points S a k) :
    let w := (1-max (time S x).val (time S y).val)*S.d (foot S x) (foot S y)
    w ≤ (out H).d x y ∧ (out H).d x y ≤
      2*w + 18*dist (time S x) (time S y) + 2*dist (base S x) (base S y) := by
  have h := H.h.sound
  obtain ⟨p,q⟩ := avg H h.sb (fun _ i _ j => (h.small _ i _ j).trans (by norm_num)) hx hy
  obtain ⟨r,s⟩ := avg H h.sc (fun _ i _ j => h.cmax i j) hx hy
  obtain ⟨i,j⟩ := fee_bound H hx hy
  have b := ((plan H).semi h.sb).nonneg hx hy
  have l : (plan H).costAvg S.b x y ≤ (out H).b x y := le_max_left ..
  have m : (out H).b x y ≤ (plan H).costAvg S.b x y + dist (base S x) (base S y) :=
    max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left b)
  have e : (out H).c x y = (plan H).costAvg S.c x y + fee S k x y := rfl
  dsimp only
  unfold Scene.d at j ⊢
  constructor <;> linarith

private lemma lip (hx : x ∈ S.U) (hy : y ∈ S.U) (t u : I) :
    (out H).d ((out H).run a k t x) ((out H).run a k u y) ≤
      20*(dist t u + (out H).d x y) := by
  obtain ⟨i,ri,pi,si⟩ := action H hx t
  obtain ⟨j,rj,pj,sj⟩ := action H hy u
  have hu := (bounds H i j).2
  change base S _ = _ at pi pj
  rw [ri,rj,pi,pj] at hu
  have he : (1-max t.val u.val)*S.d (foot S ((out H).run a k t x))
      (foot S ((out H).run a k u y)) ≤ S.d x y := by
    have h := H.h.sound.sd.nonneg hx hy
    by_cases ht : t = 1
    · simpa [ht,max_eq_left u.property.2] using h
    by_cases hv : u = 1
    · simpa [hv,max_eq_right t.property.2] using h
    rw [si ht,sj hv]
    exact mul_le_of_le_one_left h (sub_le_self _ (le_max_of_le_left t.property.1))
  rw [(ext H).d hx hy]
  linarith [dist_nonneg (x := t) (y := u),H.h.sound.pb _ hx _ hy,H.h.sound.ble hx hy,
    H.h.sound.sd.nonneg hx hy]


private lemma run_bound (hx : x ∈ S.U) (hy : y ∈ S.U) (t : I) :
    (out H).b ((out H).run a k t x) y ≤ max (dist ((out H).p x) ((out H).p y))
      ((1-t.val)*(out H).b x y + t.val*((out H).b a y + err k)) ∧
    (out H).c ((out H).run a k t x) y ≤
      (1-t.val)*(out H).c x y + t.val*((out H).c a y + err k) := by
  let e := ext H
  have h := H.h.sound
  obtain ⟨i,r,p,s⟩ := action H hx t
  let u := (out H).run a k t x
  have eq (f : N → ℝ) : (1-t.val)*f (foot S u) = (1-t.val)*f x := by
    by_cases ht : t = 1
    · simp [ht]
    rw [show foot S u = x from s ht]
  have aux (d : Score) (hd : Semi S.U d) (hm : ∀ v ∈ S.U, d v y ≤ 4) :
      (plan H).costAvg d u y + t.val*η k ≤ (1-t.val)*d x y + t.val*(d a y + err k) := by
    rw [Plan.at_old _ _ _ hy]
    change (1-(time S u).val)*d (foot S u) y + (time S u).val*(bias H).avg (fun v => d v y)
      + t.val*η k ≤ _
    have g := eq (fun v => d v y)
    rw [show time S u = t from r,g]
    have hb := bias_bound H (fun v => d v y) (hd.nonneg H.ha hy) hm
    have hl := mul_le_mul_of_nonneg_left hb t.property.1
    have he := mul_nonneg t.property.1 (ηpos k).le
    unfold η at *
    linarith
  rw [e.p _ hx,e.p _ hy,e.b _ hx _ hy,e.b _ H.ha _ hy,e.c _ hx _ hy,e.c _ H.ha _ hy]
  constructor
  · change max ((plan H).costAvg S.b u y) (dist ((out H).p u) ((out H).p y)) ≤ _
    rw [show (out H).p u = S.p x from p,e.p _ hy]
    exact max_le ((le_add_of_nonneg_right (mul_nonneg t.property.1 (ηpos k).le)).trans
      ((aux S.b h.sb (fun _ hv => (h.small _ hv _ hy).trans (by norm_num))).trans
        (le_max_right ..))) (le_max_left ..)
  change (plan H).costAvg S.c u y + fee S k u y ≤ _
  have hf := fee_max (x := u) (k := k) hy
  rw [show time S u = t from r] at hf
  exact (add_le_add_right hf _).trans (aux S.c h.sc (fun _ hv => h.cmax hv hy))


private lemma stored : key a k ∈ (out H).U := Or.inr (Or.inl ⟨root,rfl⟩)

private lemma keys {b l} (hb : key b l ∈ (out H).U) :
    key b l ∈ S.U ∨ b = a ∧ l = k := by
  rcases hb with i|⟨_,he⟩|⟨_,_,_,_,he⟩
  · exact Or.inl i
  · cases he; exact Or.inr ⟨rfl,rfl⟩
  cases he

private lemma cones : Cones (out H) := by
  have h := H.h
  have e := ext H
  have early {x} := e.earlier (y := x) h (stored H) H.fresh
  have ne {v} (hv : v ∈ S.U) : (out H).age v ≠ (out H).age (key a k) := by
    intro he
    rw [e.age _ hv,e.top _ (stored H) H.fresh] at he
    exact H.fresh (h.ages.sub _ hv (he.symm ▸ stored H))
  constructor
  · rintro b l z (i|⟨_,he⟩|⟨_,_,_,_,he⟩)
    · exact e.sub (h.cones.tips _ _ _ i)
    · cases he; exact stored H
    cases he
  · rintro b l x t (i|⟨_,he⟩|⟨_,_,_,_,he⟩)
    · exact e.sub (h.cones.sides _ _ _ _ i)
    · cases he
    cases he; exact stored H
  · intro b l hb
    rcases keys H hb with i|⟨rfl,rfl⟩
    · exact (e.old h.ages i).mpr (h.cones.anchor _ _ i)
    exact early.mpr H.ha
  · intro b l c m hb hc he
    rcases keys H hb with i|⟨rfl,rfl⟩ <;> rcases keys H hc with j|⟨rfl,rfl⟩
    · rw [e.age _ i,e.age _ j] at he
      exact h.cones.unique _ _ _ _ i j he
    · exact (ne i he).elim
    · exact (ne j he.symm).elim
    exact ⟨rfl,rfl⟩
  · intro b l i x _ ox t
    rcases keys H i with hi|⟨rfl,rfl⟩
    · rw [e.old h.ages hi] at ox
      have hx := h.ages.sub _ hi ox.1
      obtain ⟨hm,hp⟩ := h.cones.act _ _ hi _ hx ox t
      rw [e.run _ _ _ hx,e.age _ hi,e.p _ (h.ages.sub _ hi hm),e.p _ hx]
      exact ⟨hm,hp⟩
    have hx := early.mp ox
    rw [e.top _ i H.fresh,e.p _ hx]
    have ha := action H hx t
    exact ⟨ha.1,ha.2.2.1⟩
  · intro b l i x _ ox y _ oy t u
    rcases keys H i with hi|⟨rfl,rfl⟩
    · rw [e.old h.ages hi] at ox oy
      have hx := h.ages.sub _ hi ox.1
      have hy := h.ages.sub _ hi oy.1
      have h₁ := h.ages.sub _ hi (h.cones.act _ _ hi _ hx ox t).1
      have h₂ := h.ages.sub _ hi (h.cones.act _ _ hi _ hy oy u).1
      rw [e.run _ _ _ hx,e.run _ _ _ hy,e.d h₁ h₂,e.d hx hy]
      exact h.cones.lip _ _ hi _ hx ox _ hy oy _ _
    exact lip H (early.mp ox) (early.mp oy) t u
  intro b l i x _ ox w _ ow t
  rcases keys H i with hi|⟨rfl,rfl⟩
  · rw [e.old h.ages hi] at ox ow
    have hx := h.ages.sub _ hi ox.1
    have hw := h.ages.sub _ hi ow.1
    have ha := h.ages.sub _ hi (h.cones.anchor _ _ hi).1
    have ht' := h.ages.sub _ hi (h.cones.act _ _ hi _ hx ox t).1
    rw [e.run _ _ _ hx,e.p _ hx,e.p _ hw,e.b _ ht' _ hw,e.c _ ht' _ hw,e.b _ hx _ hw,
      e.c _ hx _ hw,e.b _ ha _ hw,e.c _ ha _ hw]
    exact h.cones.bound _ _ hi _ hx ox _ hw ow _
  exact run_bound H (early.mp ox) (early.mp ow) t


private lemma rebuilt (hx : x ∈ (out H).U) :
    (out H).run a k (time S x) (foot S x) = x := by
  rw [(ext H).run _ _ _ (foot_mem H hx)]
  rcases hx with hx|hx
  · simp [time_old hx,foot_old hx,Scene.run]
  rw [time_new (fresh H hx),foot_new (fresh H hx)]
  rcases hx with ⟨_,rfl⟩|⟨_,_,_,ht,rfl⟩
  · simp [param,source,Scene.run,H.h.sound.retract]
  simp [param,source,Scene.run,ht.1,ht.2]

private lemma complete (hd : Done S S.U) : Done (out H) (out H).U := by
  intro u hu hc
  obtain ⟨t,φ,hφ,lφ⟩ := CompactSpace.tendsto_subseq (fun i => time S (u i))
  have lt : Tendsto (fun n => dist (time S (u (φ n))) t) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp lφ
  have nn {x y} (i : x ∈ (out H).U) (j : y ∈ (out H).U) := (sound H).sd.nonneg i j
  by_cases ht : t = 1
  · subst t
    obtain ⟨v,ψ,hψ,lψ⟩ := CompactSpace.tendsto_subseq (fun i => base S (u (φ i)))
    have freshTip : Fresh S a k (.tip a k v) := Or.inl ⟨v,rfl⟩
    have hi : N.tip a k v ∈ (out H).U := Or.inr freshTip
    have et : time S (.tip a k v) = 1 := time_new (fresh H freshTip)
    have ep : base S (.tip a k v) = v := by
      unfold base
      rw [foot_new (fresh H freshTip)]; exact H.h.sound.retract _
    refine ⟨_,hi,fcauchy (sound H) hu hc (hφ.comp hψ) hi ?_⟩
    have lim := ((lt.comp hψ.tendsto_atTop).const_mul 18).add
      ((tendsto_iff_dist_tendsto_zero.mp lψ).const_mul 2)
    simp only [mul_zero,add_zero] at lim
    apply squeeze_zero (fun i => nn (hu _) hi) _ lim
    intro n
    have hm := (bounds H (hu (φ (ψ n))) hi).2
    rw [et,ep] at hm
    simpa only [Function.comp_apply,show (1 : I).val = 1 from rfl,max_eq_right (time S (u (φ (ψ n)))).property.2,
      sub_self,zero_mul,mul_zero,zero_add] using hm
  have it : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => ht (Subtype.ext h))
  let r := (1-t.val)/2
  have hr : 0 < r := half_pos (sub_pos.mpr it)
  have ev : ∀ᶠ i in atTop, (time S (u (φ i))).val < 1-r :=
    ((continuous_subtype_val.tendsto t).comp lφ).eventually
      (gt_mem_nhds (show t.val < 1-r by unfold r; linarith))
  obtain ⟨m,hm⟩ := eventually_atTop.1 ev
  let w := fun n => foot S (u (φ n))
  have mw (n) : w n ∈ S.U := foot_mem H (hu _)
  have cw : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, S.d (w i) (w j) < ε := by
    intro ε he
    obtain ⟨l,hl⟩ := hc _ (mul_pos hr he)
    refine ⟨max m l,?_⟩
    intro i hi j hj
    obtain ⟨i₁,i₂⟩ := max_le_iff.mp hi
    obtain ⟨j₁,j₂⟩ := max_le_iff.mp hj
    have hle : r ≤ 1-max (time S (u (φ i))).val (time S (u (φ j))).val :=
      le_sub_comm.mpr (max_le (hm i i₁).le (hm j j₁).le)
    apply lt_of_mul_lt_mul_left _ hr.le
    exact (mul_le_mul_of_nonneg_right hle (H.h.sound.sd.nonneg (mw i) (mw j))).trans_lt
      ((bounds H (hu _) (hu _)).1.trans_lt
        (hl _ (i₂.trans (hφ.id_le i)) _ (j₂.trans (hφ.id_le j))))
  obtain ⟨x,hx,lx⟩ := hd w mw cw
  have hi := (action H hx t).1
  refine ⟨_,hi,fcauchy (sound H) hu hc hφ hi ?_⟩
  have lim := (lt.add lx).const_mul 20
  rw [add_zero,mul_zero] at lim
  apply squeeze_zero (fun i => nn (hu _) hi) _ lim
  intro i
  have hb := lip H (mw i) hx (time S (u (φ i))) t
  rw [(ext H).d (mw i) hx,show (out H).run a k (time S (u (φ i))) (w i) = u (φ i)
    from rebuilt H (hu _)] at hb
  exact hb

end Cone

private lemma cone (S : Scene) (h : Good S) (hd : Done S S.U)
    (a) (ha : a ∈ S.U) (k) (hn : key a k ∉ S.U) :
    ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U := by
  let H : Cone.Request S a k := ⟨h,ha,hn⟩
  have e := Cone.ext H
  have s := Cone.sound H
  refine ⟨Cone.out H,⟨s,e.ages h (Cone.complete H hd) ?_,
    e.old_lines h ?_ (fun _ _ _ => Cone.straight H),Cone.cones H,
    (Cone.plan H).reflects h s⟩,e.toExt,fun j => hn (j (Cone.stored H))⟩
  · rintro u (i|⟨_,he⟩|⟨_,_,_,_,he⟩) hn'
    · exact (hn' i).elim
    · cases he
    cases he
  rintro _ _ _ (i|⟨_,he⟩|⟨_,_,_,_,he⟩)
  · exact i
  · cases he
  cases he


/-!
In a completion it is essential that no new equalities appear in the
triangle inequality for c, except those already accounted for by the
segments. We use a sequence of increasingly large finite penalties. For
each scale the resulting witnesses eventually lie near a fixed finite
set, so subsequential compactness is available inside a single old cut.
-/
namespace Close

private def wt (i : ℕ) := (2:ℝ)^i
private def shrink (i : ℕ) := (1/2:ℝ)^i

private lemma wt_pos (i) : 0 < wt i := by unfold wt; positivity
private lemma shrink_pos (i) : 0 < shrink i := by unfold shrink; positivity
private lemma vanishes (r : ℝ) : Tendsto (fun i => r * shrink i) atTop (𝓝 0) := by
  simpa only [mul_zero,shrink] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r

private lemma scaled {r x : ℝ} {i} (h : wt i * x ≤ r) : x ≤ r * shrink i := by
  rw [shrink,one_div_pow,← div_eq_mul_one_div]
  exact (le_div_iff₀ (wt_pos i)).mpr ((mul_comm ..).trans_le h)

private lemma geom (n : ℕ) : ∑ i ∈ Finset.range n, shrink i ≤ 2 := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, shrink i = 2-2*shrink n := by
    induction n with
    | zero => simp [shrink]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      unfold shrink
      rw [pow_succ]; ring
  rw [h]; linarith [shrink_pos n]

private structure Lift (S T : Scene) : Prop where
  h : Good S
  e : Next S T
  ages : Ages T
  sd : Semi T.U T.d
  sc : Semi T.U T.c
  cle : ∀ x ∈ T.U, ∀ y ∈ T.U, T.c x y ≤ T.d x y
  back : Back T S.U
  dense : ∀ x ∈ T.U, ∀ ε : ℝ, 0 < ε → ∃ u ∈ S.U, T.d x u < ε

variable (D : Lift S T)

private def GoodTest (T : Scene) (a p x : N) (δ : ℝ) (F : ℕ → Set N) :=
  Tests T a F ∧ F 0 = {p} ∧ ∀ n, T.test a F wt n x ≤ 2*δ

include D in
private lemma prepare (ha : a ∈ S.U) {p} (hp : p ∈ T.age a) (hx : x ∈ T.U)
    {δ : ℝ} (hδ : 0 < δ) (hd : T.d x p < δ) :
    ∃ F, GoodTest T a p x δ F := by
  have hav (i : ℕ) : ∃ F : Set N, F.Finite ∧ F.Nonempty ∧ F ⊆ T.age a ∧
      wt i*T.rad a F x ≤ δ*shrink i := by
    obtain ⟨F,hf,hn,hs,he⟩ := D.back.tight a ha x hx _ (div_pos
      (mul_pos hδ (shrink_pos i)) (wt_pos i))
    exact ⟨F,hf,hn,hs,by rw [mul_comm]; exact (le_div_iff₀ (wt_pos i)).mp he.le⟩
  choose G hf hn hs he using hav
  let F (i : ℕ) := if i = 0 then ({p} : Set N) else G i
  have g : Tests T a F := by
    intro i
    unfold F; split
    · exact ⟨finite_singleton _,singleton_nonempty _,singleton_subset_iff.mpr hp⟩
    exact ⟨hf i,hn i,hs i⟩
  refine ⟨F,g,if_pos rfl,?_⟩
  have hi (i : ℕ) : wt i * T.rad a (F i) x ≤ δ*shrink i := by
    by_cases hi : i = 0
    · subst i
      have hy := D.ages.sub _ (D.e.sub ha) hp
      have k := D.back.lip _ ha _ (finite_singleton p) (singleton_nonempty _)
        (singleton_subset_iff.mpr hp) _ hx _ hy
      simp only [F,↓reduceIte,wt,shrink,pow_zero,one_mul,mul_one]
      linarith [D.back.hit _ ha _ hp]
    simpa only [F,if_neg hi] using he i
  intro n
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hi i)
  rw [← Finset.mul_sum] at h
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left (geom n) hδ.le])

include D in
private lemma test_nn (ha : a ∈ S.U) {F} (hf : Tests T a F) (n) (hx : x ∈ T.U) :
    0 ≤ T.test a F wt n x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (wt_pos i).le
    (D.back.pos a ha _ (hf i).1 (hf i).2.1 (hf i).2.2 x hx)

/-- The estimate holds at each scale up to the current horizon. -/
private def Trapped (T : Scene) (a : N) (F : ℕ → Set N) (r : ℝ) (u : ℕ → N) :=
  (∀ n, u n ∈ T.age a) ∧ ∀ n, T.test a F wt (n+1) (u n) ≤ r

include D in
private lemma near_sets (ha : a ∈ S.U) {F} (hf : Tests T a F) {r : ℝ}
    {u} (hu : Trapped T a F r u) (n i : ℕ) (hi : i ≤ n) :
    T.rad a (F i) (u n) ≤ r * shrink i := by
  have hp := D.ages.sub _ (D.e.sub ha) (hu.1 n)
  apply scaled
  exact (Finset.single_le_sum (f := fun j => wt j * T.rad a (F j) (u n))
    (fun j _ => mul_nonneg (wt_pos j).le
      (D.back.pos a ha _ (hf j).1 (hf j).2.1 (hf j).2.2 _ hp))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (hu.2 n)

include D in
private lemma compact (ha : a ∈ S.U) {p F} (hf : Tests T a F) (h₀ : F 0 = {p})
    {r : ℝ} {u} (hu : Trapped T a F r u) (φ : ℕ → ℕ) (hm : StrictMono φ) :
    ∃ x ∈ T.age a, T.d x p ≤ r ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => T.d (u (φ (ψ n))) x) atTop (𝓝 0) := by
  have aux (n i : ℕ) : ∃ v : F i, T.d (u n) v.val ≤ T.rad a (F i) (u n) := by
    obtain ⟨v,hv,he⟩ := D.back.near _ ha _ (hf i).1 (hf i).2.1 (hf i).2.2 _ (hu.1 n)
    exact ⟨⟨v,hv⟩,he⟩
  choose v hv using aux
  let _ : TopologicalSpace N := ⊥
  let _ : DiscreteTopology N := ⟨rfl⟩
  let _ (i : ℕ) : Finite (F i) := (hf i).1.to_subtype
  obtain ⟨w,ψ,hψ,lψ⟩ := CompactSpace.tendsto_subseq (fun n => v (φ n))
  let g := φ ∘ ψ
  have hg := hm.comp hψ
  have sub := D.ages.sub _ (D.e.sub ha)
  have c : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, T.d (u (g i)) (u (g j)) < ε := by
    intro ε he
    obtain ⟨i,hi⟩ := ((vanishes r).eventually (gt_mem_nhds (half_pos he))).exists
    change r * shrink i < ε/2 at hi
    have heq := tendsto_pi_nhds.mp lψ i
    rw [nhds_discrete,tendsto_pure] at heq
    have b : ∀ᶠ n in atTop, T.d (u (g n)) (w i).val < ε/2 := by
      filter_upwards [heq,hg.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn hj
      change v (g n) i = w i at hn
      rw [← hn]
      exact ((hv _ i).trans (near_sets D ha hf hu _ _ hj)).trans_lt hi
    obtain ⟨k,hk⟩ := eventually_atTop.1 b
    refine ⟨k,?_⟩
    intro j hj l hl
    have hw := sub ((hf i).2.2 (w i).property)
    have hl' := hk l hl
    rw [D.sd.flip _ (sub (hu.1 _)) _ hw] at hl'
    linarith [hk j hj,D.sd.tri _ (sub (hu.1 (g j))) _ hw _ (sub (hu.1 (g l)))]
  obtain ⟨x,hx,lx⟩ := D.ages.done a (D.e.sub ha) _ (fun n => hu.1 (g n)) c
  refine ⟨x,hx,?_,ψ,hψ,lx⟩
  have hp : p ∈ T.age a := (hf 0).2.2 (by rw [h₀]; exact mem_singleton _)
  have bound (n : ℕ) : T.d (u n) p ≤ r := by
    have eq : (v n 0).val = p := mem_singleton_iff.mp (h₀ ▸ (v n 0).property)
    have hb := (hv n 0).trans (near_sets D ha hf hu n 0 (Nat.zero_le _))
    simpa only [eq,shrink,pow_zero,mul_one] using hb
  have lt := lx.add (tendsto_const_nhds (x := r))
  rw [zero_add] at lt
  apply ge_of_tendsto lt
  exact Eventually.of_forall fun n => by
    have he := D.sd.tri _ (sub hx) _ (sub (hu.1 (g n))) _ (sub hp)
    rw [D.sd.flip _ (sub hx) _ (sub (hu.1 (g n)))] at he
    exact he.trans (add_le_add_right (bound (g n)) _)




private lemma loss_limit (T : Scene) (flag : Bool) {x y z : N} {u v w : ℕ → N}
    (h₁ : Tendsto (fun n => T.c (u n) (v n)) atTop (𝓝 (T.c x y)))
    (h₂ : Tendsto (fun n => T.c (v n) (w n)) atTop (𝓝 (T.c y z)))
    (h₃ : Tendsto (fun n => T.c (u n) (w n)) atTop (𝓝 (T.c x z))) :
    Tendsto (fun n => T.loss flag (u n) (v n) (w n)) atTop (𝓝 (T.loss flag x y z)) := by
  cases flag
  · exact (h₁.add h₂).sub h₃
  exact h₁

private lemma loss_nn (h : Semi T.U T.c) (flag : Bool)
    (hx : x ∈ T.U) (hy : y ∈ T.U) (hz : z ∈ T.U) : 0 ≤ T.loss flag x y z := by
  cases flag
  · exact sub_nonneg.mpr (h.tri _ hx _ hy _ hz)
  exact h.nonneg hx hy

include D in
private lemma converge {u v : ℕ → N} (hu : ∀ n, u n ∈ T.U) (hv : ∀ n, v n ∈ T.U)
    (hx : x ∈ T.U) (hy : y ∈ T.U)
    (lx : Tendsto (fun n => T.d (u n) x) atTop (𝓝 0))
    (ly : Tendsto (fun n => T.d (v n) y) atTop (𝓝 0)) :
    Tendsto (fun n => T.c (u n) (v n)) atTop (𝓝 (T.c x y)) := by
  have h := D.sc
  have l := lx.add ly
  rw [add_zero] at l
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) _ l
  intro n
  rw [Real.dist_eq,abs_le]
  have i := hu n
  have j := hv n
  constructor <;> linarith [D.cle _ i _ hx,D.cle _ j _ hy,h.flip _ i _ hx,h.flip _ j _ hy,
    h.tri _ i _ hx _ j,h.tri _ hx _ hy _ j,h.tri _ hx _ i _ hy,h.tri _ i _ j _ hy]


include D in
private lemma project (ha : a ∈ S.U) (flag : Bool) (hx : x ∈ T.U) (hy : y ∈ T.U)
    (hz : z ∈ T.U) (he : T.loss flag x y z = 0)
    {p q b : N} (hp : p ∈ T.age a) (hq : q ∈ T.age a) (hb : b ∈ T.age a)
    {δ : ℝ} (hδ : 0 < δ) (ix : T.d x p < δ) (iy : T.d y q < δ) (iz : T.d z b < δ) :
    ∃ i ∈ T.age a, ∃ j ∈ T.age a, ∃ l ∈ T.age a, T.loss flag i j l = 0 ∧
      T.d x i < 8*δ ∧ T.d y j < 8*δ ∧ T.d z l < 8*δ := by
  obtain ⟨F,hf,f₀,bf⟩ := prepare D ha hp hx hδ ix
  obtain ⟨G,hg,g₀,bg⟩ := prepare D ha hq hy hδ iy
  obtain ⟨H,hh,h₀,bh⟩ := prepare D ha hb hz hδ iz
  have sub := D.ages.sub _ (D.e.sub ha)
  let r := 7*δ
  have ex (n : ℕ) : ∃ u ∈ T.age a, ∃ v ∈ T.age a, ∃ w ∈ T.age a,
      T.test a F wt (n+1) u ≤ r ∧ T.test a G wt (n+1) v ≤ r ∧
      T.test a H wt (n+1) w ≤ r ∧ T.loss flag u v w ≤ r * shrink n := by
    obtain ⟨u,hu,v,hv,w,hw,k⟩ := D.back.descend _ ha _ _ _ hf hg hh wt
      (fun i => (wt_pos i).le) (n+1) (wt n) (wt_pos n).le flag x hx y hy z hz δ hδ
    rw [he,mul_zero,zero_add] at k
    have f := test_nn D ha hf (n+1) (sub hu)
    have g := test_nn D ha hg (n+1) (sub hv)
    have h := test_nn D ha hh (n+1) (sub hw)
    have l := mul_nonneg (wt_pos n).le (loss_nn D.sc flag (sub hu) (sub hv) (sub hw))
    refine ⟨u,hu,v,hv,w,hw,?_,?_,?_,scaled ?_⟩
    all_goals unfold r; linarith [bf (n+1),bg (n+1),bh (n+1)]
  choose u hu v hv w hw fu gv kw hL using ex
  obtain ⟨i,hi,di,φ,mφ,lφ⟩ := compact D ha hf f₀ (u := u) (r := r) ⟨hu,fu⟩ id strictMono_id
  obtain ⟨j,hj,dj,ψ,mψ,lψ⟩ := compact D ha hg g₀ (u := v) (r := r) ⟨hv,gv⟩ φ mφ
  obtain ⟨l,hl,dl,θ,mθ,lθ⟩ := compact D ha hh h₀ (u := w) (r := r) ⟨hw,kw⟩
    (φ ∘ ψ) (mφ.comp mψ)
  let f := (φ ∘ ψ) ∘ θ
  have li : Tendsto (fun n => T.d (u (f n)) i) atTop (𝓝 0) :=
    lφ.comp (mψ.comp mθ).tendsto_atTop
  have lj : Tendsto (fun n => T.d (v (f n)) j) atTop (𝓝 0) := lψ.comp mθ.tendsto_atTop
  have ll : Tendsto (fun n => T.d (w (f n)) l) atTop (𝓝 0) := lθ
  have iu (n) := sub (hu (f n))
  have jv (n) := sub (hv (f n))
  have lw (n) := sub (hw (f n))
  have lim := loss_limit T flag (u := u ∘ f) (v := v ∘ f) (w := w ∘ f)
    (converge D iu jv (sub hi) (sub hj) li lj)
    (converge D jv lw (sub hj) (sub hl) lj ll)
    (converge D iu lw (sub hi) (sub hl) li ll)
  refine ⟨i,hi,j,hj,l,hl,tendsto_nhds_unique lim ?_,?_,?_,?_⟩
  · exact squeeze_zero (fun n => loss_nn D.sc flag (iu n) (jv n) (lw n))
      (fun n => hL (f n)) ((vanishes r).comp ((mφ.comp mψ).comp mθ).tendsto_atTop)
  · unfold r at di
    linarith [D.sd.tri _ hx _ (sub hp) _ (sub hi),D.sd.flip _ (sub hi) _ (sub hp)]
  · unfold r at dj
    linarith [D.sd.tri _ hy _ (sub hq) _ (sub hj),D.sd.flip _ (sub hj) _ (sub hq)]
  unfold r at dl
  linarith [D.sd.tri _ hz _ (sub hb) _ (sub hl),D.sd.flip _ (sub hl) _ (sub hb)]


include D in
private lemma approx (flag : Bool) (hx : x ∈ T.U) (hy : y ∈ T.U) (hz : z ∈ T.U)
    (he : T.loss flag x y z = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ i ∈ S.U, ∃ j ∈ S.U, ∃ l ∈ S.U, S.loss flag i j l = 0 ∧
      T.d x i < ε ∧ T.d y j < ε ∧ T.d z l < ε := by
  have hδ : 0 < ε/8 := by linarith
  obtain ⟨p,hp,ix⟩ := D.dense _ hx _ hδ
  obtain ⟨q,hq,iy⟩ := D.dense _ hy _ hδ
  obtain ⟨b,hb,iz⟩ := D.dense _ hz _ hδ
  obtain ⟨u,hu,pu,qu⟩ := D.h.ages.join hp hq
  obtain ⟨a,ha,ua,ba⟩ := D.h.ages.join hu hb
  have pa := D.h.ages.down _ ha _ ua pu
  have qa := D.h.ages.down _ ha _ ua qu
  rw [← D.e.age _ ha] at pa qa ba
  obtain ⟨i,hi,j,hj,l,hl,eq,di,dj,dl⟩ := project D ha flag hx hy hz he pa qa ba hδ ix iy iz
  rw [D.e.age _ ha] at hi hj hl
  have sub := D.h.ages.sub _ ha
  rw [D.e.loss (sub hi) (sub hj) (sub hl)] at eq
  exact ⟨i,sub hi,j,sub hj,l,sub hl,eq,by linarith,by linarith,by linarith⟩

include D in
private lemma zero (hx : x ∈ T.U) (hy : y ∈ T.U) (hc : T.c x y = 0) : T.d x y = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (D.sd.nonneg hx hy)
  intro hp
  obtain ⟨i,hi,j,hj,_,_,he,di,dj,_⟩ := approx D true hx hy hx hc _ (half_pos hp)
  have h : i = j := D.h.sound.sep _ hi _ hj he
  subst j
  linarith [D.sd.tri _ hx _ (D.e.sub hi) _ hy,D.sd.flip _ hy _ (D.e.sub hi)]

private lemma internal (s t u : I) (h : dist s t + dist t u = dist s u) :
    min (dist s t) (dist t u) ≤ min t.val (1-t.val) := by
  simp only [Subtype.dist_eq,Real.dist_eq] at *
  have i := min_le_left |s.val-t.val| |t.val-u.val|
  have j := min_le_right |s.val-t.val| |t.val-u.val|
  have p := le_abs_self (s.val-t.val)
  have q := neg_le_abs (s.val-t.val)
  have r := le_abs_self (t.val-u.val)
  have k := neg_le_abs (t.val-u.val)
  rcases le_total s.val u.val with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at h
    exact le_min (by linarith [s.property.1]) (by linarith [u.property.2])
  rw [abs_of_nonneg (sub_nonneg.mpr a)] at h
  exact le_min (by linarith [u.property.1]) (by linarith [s.property.2])

private lemma on_cut (h : Good S) (e : S.bar a b) (t : I) :
    edge a b t ∈ S.age (.edge a b mid) := by
  rcases endpoints t with rfl|rfl|ht
  · rw [edge_zero]; exact (h.lines.born _ _ e).2.1.1
  · rw [edge_one]; exact (h.lines.born _ _ e).2.2.1
  obtain ⟨i,j⟩ := h.lines.whole _ _ e _ ht
  rw [edge_open _ _ ht,← j]; exact h.ages.mem _ i

private lemma old_segment (h : Good S) {q} (hq : q ∈ S.U)
    (hx : x ∈ S.U) (hy : y ∈ S.U) (hz : z ∈ S.U) (he : S.gap x y z = 0)
    (hi : S.c y q < S.c x y) (hj : S.c y q < S.c y z) :
    x ∈ S.age q ∧ y ∈ S.age q ∧ z ∈ S.age q := by
  have hn : x ≠ y := fun e => by
    subst x; linarith [h.sound.sc.nonneg hy hq,h.sound.sc.self _ hy]
  have hm : y ≠ z := fun e => by
    subst z; linarith [h.sound.sc.nonneg hy hq,h.sound.sc.self _ hy]
  obtain ⟨a,b,⟨e,s,rfl⟩,⟨_,t,rfl⟩,⟨_,u,rfl⟩⟩ :=
    h.lines.straight _ hx _ hy _ hz hn hm he
  have hp := h.sound.cpos (h.left e) (h.right e) (h.lines.born _ _ e).1
  have speed := fun i j => (h.lines.speed _ _ e i j).2
  unfold Scene.gap at he
  rw [speed,speed,speed,← mul_add,sub_eq_zero] at he
  have k := internal s t u (mul_left_cancel₀ hp.ne' he)
  have bound : S.c (edge a b t) q < min t.val (1-t.val)*S.c a b := by
    rw [speed] at hi hj
    have hu := mul_le_mul_of_nonneg_left k hp.le
    rw [mul_min_of_nonneg _ _ hp.le] at hu
    rw [mul_comm]; exact (lt_min hi hj).trans_le hu
  have ht : openI t := by
    rcases endpoints t with rfl|rfl|ht
    · simp at bound
      exact (not_lt_of_ge (h.sound.sc.nonneg hy hq) bound).elim
    · simp at bound
      exact (not_lt_of_ge (h.sound.sc.nonneg hy hq) bound).elim
    exact ht
  have inq := h.ages.ge hq e (fun ho => (h.lines.apart _ _ e t ht _ hq ho).not_gt bound)
  have sub := h.ages.down _ hq _ inq
  exact ⟨sub (on_cut h e s),sub (on_cut h e t),sub (on_cut h e u)⟩


include D in
private lemma closed (ht : Sound T) (ha : a ∈ S.U) (hx : x ∈ T.U)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v ∈ S.age a, T.d x v < ε) : x ∈ S.U := by
  choose v hv hi using fun i => h _ (shrink_pos i)
  have hv' (i) : v i ∈ T.age a := by rw [D.e.age _ ha]; exact hv i
  have hm (i) := D.e.sub (D.h.ages.sub _ ha (hv i))
  have l : Tendsto (fun n => T.d x (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => D.sd.nonneg hx (hm n)) (fun n => (hi n).le)
      (by simpa only [one_mul] using vanishes 1)
  have c : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, T.d (v i) (v j) < ε := by
    intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨k,?_⟩
    intro i hii j hj
    have f : T.d x (v i) < ε/2 := hk i hii
    have g : T.d x (v j) < ε/2 := hk j hj
    linarith [D.sd.flip _ hx _ (hm i),D.sd.tri _ (hm i) _ hx _ (hm j)]
  obtain ⟨u,hu,lu⟩ := D.ages.done _ (D.e.sub ha) _ hv' c
  have i := D.ages.sub _ (D.e.sub ha) hu
  have lim := l.add lu
  rw [add_zero] at lim
  have eq := ht.eq hx i (le_antisymm
    (ge_of_tendsto lim (Eventually.of_forall fun n => D.sd.tri _ hx _ (hm n) _ i))
    (D.sd.nonneg hx i))
  rw [eq]
  rw [D.e.age _ ha] at hu
  exact D.h.ages.sub _ ha hu

include D in
private lemma straight (ht : Sound T) (hf : FarTriple T x y z) : T.aligned x y z := by
  have hx := hf.1
  have hy := hf.2.1
  have hz := hf.2.2.1
  let r := min (T.c x y) (T.c y z) / 5
  have hr : 0 < r := div_pos (lt_min (ht.cpos hx hy hf.2.2.2.1)
    (ht.cpos hy hz hf.2.2.2.2.1)) (by norm_num)
  obtain ⟨q,hq,dq⟩ := D.dense _ hy _ hr
  have aux (ε : ℝ) (he : 0 < ε) :
      ∃ i ∈ S.age q, ∃ j ∈ S.age q, ∃ k ∈ S.age q,
        T.d x i < ε ∧ T.d y j < ε ∧ T.d z k < ε := by
    obtain ⟨i,hi,j,hj,k,hk,hg,di,dj,dk⟩ :=
      approx D false hx hy hz hf.2.2.2.2.2 _ (lt_min he hr)
    obtain ⟨ix,ix'⟩ := lt_min_iff.mp di
    obtain ⟨jy,jy'⟩ := lt_min_iff.mp dj
    obtain ⟨kz,kz'⟩ := lt_min_iff.mp dk
    have mi := D.e.sub hi
    have mj := D.e.sub hj
    have mk := D.e.sub hk
    have mq := D.e.sub hq
    have cj : S.c j q < 2*r := by
      rw [← D.e.c _ hj _ hq]
      linarith [ht.cle mj mq,D.sd.tri _ mj _ hy _ mq,D.sd.flip _ hy _ mj]
    have cij : 2*r < S.c i j := by
      rw [← D.e.c _ hi _ hj]
      have f : 5*r ≤ T.c x y := by unfold r; linarith [min_le_left (T.c x y) (T.c y z)]
      linarith [D.sc.tri _ hx _ mi _ hy,D.sc.tri _ mi _ mj _ hy,D.sc.flip _ hy _ mj,
        ht.cle hx mi,ht.cle hy mj]
    have cjk : 2*r < S.c j k := by
      rw [← D.e.c _ hj _ hk]
      have f : 5*r ≤ T.c y z := by unfold r; linarith [min_le_right (T.c x y) (T.c y z)]
      linarith [D.sc.tri _ hy _ mj _ hz,D.sc.tri _ mj _ mk _ hz,D.sc.flip _ hz _ mk,
        ht.cle hy mj,ht.cle hz mk]
    obtain ⟨ui,uj,uk⟩ := old_segment D.h hq hi hj hk hg (cj.trans cij) (cj.trans cjk)
    exact ⟨i,ui,j,uj,k,uk,ix,jy,kz⟩
  apply old_aligned D.h D.e.toExt _ _ _ hf
  · apply closed D ht hq hx
    intro ε he
    obtain ⟨i,hi,_,_,_,_,e,_⟩ := aux _ he
    exact ⟨i,hi,e⟩
  · apply closed D ht hq hy
    intro ε he
    obtain ⟨_,_,j,hj,_,_,_,e,_⟩ := aux _ he
    exact ⟨j,hj,e⟩
  apply closed D ht hq hz
  intro ε he
  obtain ⟨_,_,_,_,k,hk,_,_,e⟩ := aux _ he
  exact ⟨k,hk,e⟩


/- We label the points of the ordinary metric completion with names from
N. Only names of the form lim can be added here. Any such name already
in use has all of its entries in a single complete earlier cut. -/
private def CSeq (d : Score) (u : ℕ → N) :=
  ∀ ε : ℝ, 0 < ε → ∃ k, ∀ i ≥ k, ∀ j ≥ k, d (u i) (u j) < ε

private structure Data (S : Scene) where
  U : Set N
  sub : S.U ⊆ U
  seq : N → ℕ → N
  mem : ∀ x n, seq x n ∈ S.U
  const : ∀ x ∈ S.U, ∀ n, seq x n = x
  cs : ∀ x, CSeq S.d (seq x)
  new : ∀ x ∈ U, x ∉ S.U → ∃ u, x = N.lim u ∧ ∀ n, u n ∈ S.U
  d : Score
  eq : ∀ x ∈ U, ∀ y ∈ U, d x y = 0 → x = y
  lim : ∀ x y, Tendsto (fun n => S.d (seq x n) (seq y n)) atTop (𝓝 (d x y))
  dense : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ u ∈ S.U, d x u < ε
  done : ∀ u : ℕ → N, (∀ n, u n ∈ U) → CSeq d u →
    ∃ x ∈ U, Tendsto (fun n => d (u n) x) atTop (𝓝 0)

open UniformSpace in
private lemma make (h : Good S) : Nonempty (Data S) := by
  classical
  let _ := space h.sound
  let Y := Completion S.U
  let f : S.U → Y := Completion.coe'
  have inj : Function.Injective f := Completion.coe_injective S.U
  have distf (x y : S.U) : dist (f x) (f y) = S.d x y := Completion.dist_eq x y
  have approxY (y : Y) : ∃ u : ℕ → S.U,
      Tendsto (fun n => f (u n)) atTop (𝓝 y) ∧ ∀ x, f x = y → ∀ n, u n = x := by
    by_cases i : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := i
      exact ⟨fun _ => x,tendsto_const_nhds,fun z hz _ => inj hz.symm⟩
    obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp
      (show y ∈ closure (Set.range f) from Completion.denseRange_coe _)
    choose u hu using hw
    exact ⟨u,lim.congr (fun n => (hu n).symm),fun x e => (i ⟨x,e⟩).elim⟩
  choose u lim old using approxY
  let seq (y : Y) (n : ℕ) := (u y n).val
  have mem (y : Y) (n) : seq y n ∈ S.U := (u y n).property
  have cs (y : Y) : CSeq S.d (seq y) := by
    intro ε he
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp (lim y).cauchySeq ε he
    exact ⟨k,fun i hi j hj => (distf _ _).symm.trans_lt (hk i hi j hj)⟩
  have used (y : Y) (hy : N.lim (seq y) ∈ S.U) : y ∈ Set.range f := by
    obtain ⟨x,hx,he⟩ := h.ages.done _ hy _ (h.ages.lim _ hy) (cs y)
    let z : S.U := ⟨x,h.ages.sub _ hy hx⟩
    refine ⟨z,tendsto_nhds_unique ?_ (lim y)⟩
    rw [tendsto_iff_dist_tendsto_zero]
    exact he.congr fun n => (distf (u y n) z).symm
  let code (y : Y) : N := if i : y ∈ Set.range f then (Classical.choose i).val
    else .lim (seq y)
  have coe (x : S.U) : code (f x) = x.val := by
    have hx : f x ∈ Set.range f := ⟨x,rfl⟩
    unfold code
    rw [dif_pos hx]
    exact congrArg Subtype.val (inj (Classical.choose_spec hx))
  have fresh (y : Y) (i : y ∉ Set.range f) : code y ∉ S.U := by
    unfold code; rw [dif_neg i]
    exact fun k => i (used _ k)
  have ci : Function.Injective code := by
    intro y z he
    by_cases i : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := i
      rw [coe] at he
      by_cases j : z ∈ Set.range f
      · obtain ⟨w,rfl⟩ := j
        rw [coe] at he
        exact congrArg f (Subtype.ext he)
      exact (fresh z j (he ▸ x.property)).elim
    by_cases j : z ∈ Set.range f
    · obtain ⟨w,rfl⟩ := j
      rw [coe] at he
      exact (fresh y i (he.symm ▸ w.property)).elim
    unfold code at he
    rw [dif_neg i,dif_neg j] at he
    have hs := N.lim.inj he
    have hu : u y = u z := funext fun n => Subtype.ext (congrFun hs n)
    have l := lim y
    rw [hu] at l
    exact tendsto_nhds_unique l (lim z)
  let _ : Nonempty Y := ⟨f ⟨_,h.sound.base root⟩⟩
  let g := Function.invFun code
  have gc (y) : g (code y) = y := Function.leftInverse_invFun ci y
  have gf (x : S.U) : g x.val = f x := by rw [← coe x,gc]
  have sub : S.U ⊆ Set.range code := fun x hx => ⟨f ⟨x,hx⟩,coe _⟩
  refine ⟨⟨Set.range code,sub,fun x => seq (g x),fun x => mem (g x),?_,
    fun x => cs (g x),?_,fun x y => dist (g x) (g y),?_,?_,?_,?_⟩⟩
  · intro x hx n
    exact congrArg Subtype.val (old (g x) ⟨x,hx⟩ (gf _).symm n)
  · rintro _ ⟨y,rfl⟩ hn
    have i : y ∉ Set.range f := by
      rintro ⟨x,rfl⟩
      rw [coe] at hn
      exact hn x.property
    exact ⟨seq y,dif_neg i,mem _⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [gc,gc] at he
    exact congrArg code (dist_eq_zero.mp he)
  · intro x y
    exact ((lim (g x)).dist (lim (g y))).congr fun n => distf _ _
  · intro x _ ε he
    obtain ⟨n,hn⟩ := ((tendsto_iff_dist_tendsto_zero.mp (lim (g x))).eventually
      (gt_mem_nhds he)).exists
    exact ⟨_,(u (g x) n).property,by rw [gf,dist_comm]; exact hn⟩
  intro w _ hc
  have hw : CauchySeq (fun n => g (w n)) := Metric.cauchySeq_iff.mpr hc
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hw
  refine ⟨code y,⟨y,rfl⟩,?_⟩
  rw [gc]
  exact tendsto_iff_dist_tendsto_zero.mp hy


namespace Data

private instance : Nonempty B := ⟨root⟩

private def value (A : Data S) (d : Score) (x y : N) :=
  atTop.limUnder fun n => d (A.seq x n) (A.seq y n)

open scoped Classical in
private def out (A : Data S) : Scene where
  U := A.U
  age x := if x ∈ S.U then S.age x else A.U
  p x := atTop.limUnder fun n => S.p (A.seq x n)
  b := A.value S.b
  c := A.value S.c
  rad a F x := if a ∈ S.U then atTop.limUnder fun n => S.rad a F (A.seq x n)
    else radius A.d F x

variable (A : Data S)

private lemma same (d : Score) (hx : x ∈ S.U) (hy : y ∈ S.U) : A.value d x y = d x y := by
  apply Filter.Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr fun n => by rw [A.const x hx,A.const y hy]

private lemma ext : Ext S A.out where
  sub := A.sub
  age _ hx := if_pos hx
  p x hx := by
    apply Filter.Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr fun n => by rw [A.const x hx]
  b _ hx _ hy := A.same _ hx hy
  c _ hx _ hy := A.same _ hx hy
  rad a ha F x hx := by
    simp only [out,if_pos ha]
    apply Filter.Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr fun n => by rw [A.const x hx]

private lemma limit {Y : Type} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {u : ℕ → Y} (hc : CauchySeq u) : Tendsto u atTop (𝓝 (atTop.limUnder u)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rwa [hx.limUnder_eq]

private lemma limit_one {Y : Type} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    (f : N → Y) (hf : ∀ x ∈ S.U, ∀ y ∈ S.U, dist (f x) (f y) ≤ S.d x y) (x) :
    Tendsto (fun n => f (A.seq x n)) atTop (𝓝 (atTop.limUnder fun n => f (A.seq x n))) := by
  apply limit
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨k,hk⟩ := A.cs x ε he
  exact ⟨k,fun i hi j hj => (hf _ (A.mem x i) _ (A.mem x j)).trans_lt (hk i hi j hj)⟩

private lemma limit_two {f} (hf : Semi S.U f)
    (hb : ∀ x ∈ S.U, ∀ y ∈ S.U, f x y ≤ S.d x y) (x y : N) :
    Tendsto (fun n => f (A.seq x n) (A.seq y n)) atTop (𝓝 (A.value f x y)) := by
  apply limit
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨k,hk⟩ := A.cs x _ (half_pos he)
  obtain ⟨l,hl⟩ := A.cs y _ (half_pos he)
  refine ⟨max k l,?_⟩
  intro i hi j hj
  obtain ⟨i₁,i₂⟩ := max_le_iff.mp hi
  obtain ⟨j₁,j₂⟩ := max_le_iff.mp hj
  have u := A.mem x i
  have v := A.mem x j
  have w := A.mem y i
  have z := A.mem y j
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hb _ u _ v,hb _ w _ z,hk i i₁ j j₁,hl i i₂ j j₂,
    hf.flip _ u _ v,hf.flip _ w _ z,hf.tri _ u _ v _ w,hf.tri _ v _ z _ w,
    hf.tri _ v _ u _ z,hf.tri _ u _ w _ z]


variable (h : Good S)

include h
private lemma lim_b (x y : N) :
    Tendsto (fun n => S.b (A.seq x n) (A.seq y n)) atTop (𝓝 (A.out.b x y)) :=
  A.limit_two h.sound.sb (fun _ hx _ hy => h.sound.ble hx hy) x y

private lemma lim_c (x y : N) :
    Tendsto (fun n => S.c (A.seq x n) (A.seq y n)) atTop (𝓝 (A.out.c x y)) :=
  A.limit_two h.sound.sc (fun _ hx _ hy => h.sound.cle hx hy) x y

private lemma lim_p (x : N) :
    Tendsto (fun n => S.p (A.seq x n)) atTop (𝓝 (A.out.p x)) :=
  A.limit_one S.p (fun _ hx _ hy => (h.sound.pb _ hx _ hy).trans (h.sound.ble hx hy)) x

private lemma lim_rad (ha : a ∈ S.U) {F : Set N} (hf : F.Finite) (hn : F.Nonempty)
    (hs : F ⊆ S.age a) (x : N) :
    Tendsto (fun n => S.rad a F (A.seq x n)) atTop (𝓝 (A.out.rad a F x)) := by
  have h₁ : ∀ i ∈ S.U, ∀ j ∈ S.U, dist (S.rad a F i) (S.rad a F j) ≤ S.d i j := by
    intro i hi j hj
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [h.refl.lip _ ha _ hf hn hs _ hi _ hj,
      h.refl.lip _ ha _ hf hn hs _ hj _ hi,h.sound.sd.flip _ hi _ hj]
  simp only [out,if_pos ha]
  exact A.limit_one _ h₁ x

private lemma lim_d (x y : N) :
    Tendsto (fun n => S.d (A.seq x n) (A.seq y n)) atTop (𝓝 (A.out.d x y)) :=
  (A.lim_b h x y).add (A.lim_c h x y)

private lemma dd : A.out.d = A.d :=
  funext fun x => funext fun y => tendsto_nhds_unique (A.lim_d h x y) (A.lim x y)

private lemma next : Next S A.out where
  toExt := A.ext
  top _ _ hn := if_neg hn
  radii _ _ hn F x := by rw [A.dd h]; exact if_neg hn

private lemma complete : Done A.out A.out.U := by
  unfold Done
  rw [A.dd h]
  exact A.done

omit h in
private lemma semi {f g} (hf : Semi S.U f) (hl : ∀ x y,
    Tendsto (fun n => f (A.seq x n) (A.seq y n)) atTop (𝓝 (g x y))) :
    Semi A.out.U g where
  self x _ := tendsto_nhds_unique (hl x x) (tendsto_const_nhds.congr fun n =>
    (hf.self _ (A.mem x n)).symm)
  flip x _ y _ := tendsto_nhds_unique (hl x y) ((hl y x).congr fun n =>
    hf.flip _ (A.mem y n) _ (A.mem x n))
  tri x _ y _ z _ := le_of_tendsto_of_tendsto (hl x z) ((hl x y).add (hl y z))
    (Eventually.of_forall fun n => hf.tri _ (A.mem x n) _ (A.mem y n) _ (A.mem z n))

private lemma ages : Ages A.out := by
  apply (A.next h).ages h (A.complete h)
  intro u hu hn n
  obtain ⟨v,e,hv⟩ := A.new _ hu hn
  cases e
  exact A.sub (hv n)


private lemma lim_test (ha : a ∈ S.U) {F} (hf : Tests S a F) (v n x) :
    Tendsto (fun i => S.test a F v n (A.seq x i)) atTop (𝓝 (A.out.test a F v n x)) := by
  unfold Scene.test
  apply tendsto_finsetSum
  exact fun j _ => (A.lim_rad h ha (hf j).1 (hf j).2.1 (hf j).2.2 x).const_mul _

private lemma lim_loss (flag : Bool) (x y z : N) :
    Tendsto (fun i => S.loss flag (A.seq x i) (A.seq y i) (A.seq z i))
      atTop (𝓝 (A.out.loss flag x y z)) := by
  cases flag
  · exact ((A.lim_c h x y).add (A.lim_c h y z)).sub (A.lim_c h x z)
  exact A.lim_c h x y

private lemma back_lip (ha : a ∈ S.U) {F : Set N} (hf : F.Finite) (hn : F.Nonempty)
    (hs : F ⊆ S.age a) (x y) : A.out.rad a F x ≤ A.out.rad a F y + A.out.d x y :=
  le_of_tendsto_of_tendsto (A.lim_rad h ha hf hn hs x)
    ((A.lim_rad h ha hf hn hs y).add (A.lim_d h x y))
      (Eventually.of_forall fun n => h.refl.lip _ ha _ hf hn hs _ (A.mem x n) _ (A.mem y n))

private lemma back : Back A.out S.U := by
  have e := A.ext
  constructor
  · intro a ha x hx
    rw [e.age _ ha] at hx
    rw [e.rad _ ha _ _ (h.ages.sub _ ha hx)]
    exact h.refl.hit _ ha _ hx
  · intro a ha F hf hn hs x hx
    rw [e.age _ ha] at hs hx
    obtain ⟨y,hy,he⟩ := h.refl.near a ha F hf hn hs x hx
    have i := h.ages.sub _ ha hx
    exact ⟨y,hy,by rw [e.d i (h.ages.sub _ ha (hs hy)),e.rad _ ha _ _ i]; exact he⟩
  · intro a ha F hf hn hs x _
    rw [e.age _ ha] at hs
    exact ge_of_tendsto (A.lim_rad h ha hf hn hs x) (Eventually.of_forall fun n =>
      h.refl.pos _ ha _ hf hn hs _ (A.mem x n))
  · intro a ha F hf hn hs x _ y _
    rw [e.age _ ha] at hs
    exact A.back_lip h ha hf hn hs x y
  · intro a ha x hx ε he
    obtain ⟨y,hy,hd⟩ := A.dense x hx _ (half_pos he)
    obtain ⟨F,hf,hn,hs,hf'⟩ := h.refl.tight _ ha _ hy _ (half_pos he)
    refine ⟨F,hf,hn,by rw [e.age _ ha]; exact hs,?_⟩
    have hb := A.back_lip h ha hf hn hs x y
    rw [e.rad _ ha _ _ hy,A.dd h] at hb
    linarith
  · intro a ha F G hg hn hs ht x _
    rw [e.age _ ha] at ht
    exact le_of_tendsto_of_tendsto (A.lim_rad h ha hg (hn.mono hs) ht x)
      (A.lim_rad h ha (hg.subset hs) hn (hs.trans ht) x)
      (Eventually.of_forall fun n => h.refl.mono _ ha _ _ hg hn hs ht _ (A.mem x n))
  intro a ha F G H hf hg hh v hv n r hr flag x _ y _ z _ ε hε
  unfold Tests at hf hg hh
  rw [e.age _ ha] at hf hg hh ⊢
  have lim := ((((A.lim_loss h flag x y z).const_mul r).add (A.lim_test h ha hf v n x)).add
    (A.lim_test h ha hg v n y)).add (A.lim_test h ha hh v n z)
  let b := r*A.out.loss flag x y z + A.out.test a F v n x +
    A.out.test a G v n y + A.out.test a H v n z
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds (lt_add_of_pos_right b (half_pos hε)))).exists
  change r*S.loss flag (A.seq x i) (A.seq y i) (A.seq z i) + S.test a F v n (A.seq x i) +
    S.test a G v n (A.seq y i) + S.test a H v n (A.seq z i) < b + ε/2 at hi
  obtain ⟨u,hu,w,hw,t,ht,k⟩ := h.refl.descend _ ha _ _ _ hf hg hh v hv n r hr flag
    _ (A.mem x i) _ (A.mem y i) _ (A.mem z i) _ (half_pos hε)
  have sub := h.ages.sub _ ha
  refine ⟨u,hu,w,hw,t,ht,?_⟩
  rw [e.loss (sub hu) (sub hw) (sub ht),e.test ha (sub hu),e.test ha (sub hw),e.test ha (sub ht)]
  unfold b at hi
  linarith


private lemma lift : Lift S A.out where
  h := h
  e := A.next h
  ages := A.ages h
  sd := A.semi h.sound.sd (A.lim_d h)
  sc := A.semi h.sound.sc (A.lim_c h)
  cle x _ y _ := le_of_tendsto_of_tendsto (A.lim_c h x y) (A.lim_d h x y)
    (Eventually.of_forall fun n => h.sound.cle (A.mem x n) (A.mem y n))
  back := A.back h
  dense := by rw [A.dd h]; exact A.dense

private lemma sound : Sound A.out where
  sb := A.semi h.sound.sb (A.lim_b h)
  sc := (A.lift h).sc
  pb x _ y _ := le_of_tendsto_of_tendsto ((A.lim_p h x).dist (A.lim_p h y)) (A.lim_b h x y)
    (Eventually.of_forall fun n => h.sound.pb _ (A.mem x n) _ (A.mem y n))
  sep x hx y hy he := by
    have hd := zero (A.lift h) hx hy he
    rw [A.dd h] at hd
    exact A.eq _ hx _ hy hd
  small x _ y _ := le_of_tendsto (A.lim_b h x y)
    (Eventually.of_forall fun n => h.sound.small _ (A.mem x n) _ (A.mem y n))
  cap x _ := le_of_tendsto (A.lim_c h x (.start root))
    (Eventually.of_forall fun n => by
      rw [A.const _ (h.sound.base root)]
      exact h.sound.cap _ (A.mem x n))
  base z := A.sub (h.sound.base z)
  retract z := (A.ext.p _ (h.sound.base z)).trans (h.sound.retract z)
  initb x y := (A.ext.b _ (h.sound.base x) _ (h.sound.base y)).trans (h.sound.initb x y)
  initc x y := (A.ext.c _ (h.sound.base x) _ (h.sound.base y)).trans (h.sound.initc x y)

private lemma good : Good A.out := by
  have e := A.next h
  have s := A.sound h
  refine ⟨s,A.ages h,e.old_lines h ?_ (fun _ _ _ => straight (A.lift h) s),
    e.old_cones h ?_ ?_,reflection s e.top e.radii (A.back h)⟩
  · intro a b t i
    by_contra hn
    obtain ⟨u,hu,_⟩ := A.new _ i hn
    cases hu
  · intro a k z i
    by_contra hn
    obtain ⟨u,hu,_⟩ := A.new _ i hn
    cases hu
  intro a k x t i
  by_contra hn
  obtain ⟨u,hu,_⟩ := A.new _ i hn
  cases hu

private lemma strict (hd : ¬ Done S S.U) : ¬ A.out.U ⊆ S.U := by
  intro i
  apply hd
  intro u hu hc
  obtain ⟨x,hx,lx⟩ := A.complete h u (fun n => A.sub (hu n)) (by
    intro ε he
    obtain ⟨k,hk⟩ := hc ε he
    exact ⟨k,fun p hp q hq => (A.ext.d (hu p) (hu q)).trans_lt (hk p hp q hq)⟩)
  exact ⟨x,i hx,lx.congr fun n => A.ext.d (hu n) (i hx)⟩

end Data

end Close

private lemma finish (S : Scene) (h : Good S) (hd : ¬ Done S S.U) :
    ∃ T, Good T ∧ Ext S T ∧ ¬ T.U ⊆ S.U := by
  obtain ⟨A⟩ := Close.make h
  exact ⟨A.out,A.good h,A.ext,A.strict h hd⟩

end Enlarge

end

theorem OMA.solution : type_of% @OMA.S_mo_429553.main := by
  exact Enlarge.construct Enlarge.initial Enlarge.finish Enlarge.bridge Enlarge.cone

