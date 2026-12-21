import OMAStatements.S_mo_337031

/-!
# Geometric rough paths form a Hilbert space up to homeomorphism
Source: https://mathoverflow.net/questions/337031/is-the-space-of-p-geometric-rough-paths-is-homeomorphic-to-frechet-space
Credit: @Cameron-Lyons

Use based paths, positive duration scaled to 1, positive spatial
dimension and the usual p-variation closure of smooth signatures.
For 1 < p < ∞ the space is homeomorphic to ℓ². If starting points
are included, take the product with the finite-dimensional space
of starting points. The zero-dimensional or zero-duration based
case is a point. For p=1 the closure of smooth paths in variation
is isometric by differentiation to L¹, already a Banach space
(and homeomorphic to ℓ² by the Anderson-Kadec theorem). If one
starts with all continuous bounded variation paths at p=1, their
variation norm also gives a Banach space.

We use Toruńczyk's criterion as stated in Kubiś, Sakai and Yaguchi,
Hyperspaces of separable Banach spaces with the Wijsman topology,
Theorem 2.1: https://users.math.cas.cz/kubis/dvis/WHB.pdf
For a separable completely metrizable space it is necessary and
sufficient to be an absolute retract and have discrete approximation
for the countable sum of successive cubes. Positive continuous gauges
describe the limitation topology. The proof below establishes both
conditions, allowing even arbitrary compact spaces instead of cubes.

Here are the precise path operations for the application. Put
l = floor p and take values in the step l free nilpotent group on
the spatial generators, in truncated tensor coordinates. Use the
complete inhomogeneous metric d given by the maximum over 1 ≤ k ≤ l
of the p/k-variation norms of the differences of the k-th levels
of the two increment maps. These norms take the supremum over
partitions of the ℓ^(p/k) norm. The space is Polish. See Friz
and Victoir, A Note on the Notion of Geometric Rough Paths,
https://arxiv.org/abs/math/0403115, in particular the discussion
after Theorem 26. Equivalently, closure gives completeness by
levelwise completeness, and rational polygonal lifts are dense.

Splice two paths by using the increments of the second up to the
clamped time t, then the first on the rest. This is geometric by
approximation and concatenation. At a fixed cut, changing the two
inputs changes the result by at most C M times the sum of the two
local d-errors, where M is one plus the sum of the distances of the
inputs from the trivial path. Indeed, in any partition only one
interval can straddle the cut. Its level k increment is the sum
of the products of levels i and k-i on the two sides, by Chen's
identity. Subtract by changing one factor at a time. This also
gives the uniform estimate at the diagonal required in splicing.
Moving the cut is continuous, by the same estimate twice and
vanishing local variation on shrinking intervals. The latter is
immediate for smooth lifts and passes to their closure.

Sampling. Read the log increments on a uniform grid of 2^n cells.
Use any fixed coordinates and pad the finite tuple with zeros.
Draw by joining the prescribed increments by horizontal polygonal
paths, continuously in the increments, of lengths ≤ C times their
Carnot distances from the identity. To see that the choice can be
made continuously, use a homogeneous Lie basis of iterated brackets.
For a degree k bracket use the corresponding word of group
commutators of horizontal segments. Its log starts with that
bracket in degree k. Scaling lengths by |a|^(1/k) and reversing
the word for negative a gives coefficient a, continuously through
zero. Correct the log coordinates in increasing degree by these
words. No lower degree is changed. Use fixed time slots, including
for zero segments. The length is continuous, homogeneous of degree
one and bounded on the compact homogeneous unit sphere. This
constructs draw on all arrays, since exponentiating any log
coordinates gives a group element. Finite concatenation is
continuous, even in variation before lifting.

For clarity about convergence in sampled, let X_j → X and n_j → ∞.
For each k the sum over cells of the p/k-th powers of the local
level k variation norms of X_j tends to zero. For a fixed smooth
lift the sum is O(mesh^(p-1)), by estimating each cell with its
length. Pass to the limit by Minkowski, since all cell partitions
can be joined. For the interpolants the same conclusion follows
from the length bound and equivalence of the Carnot norm with
max_k |g^k|^(1/k). Compare an arbitrary partition. Intervals inside
cells are already handled by these sums. Split every remaining
interval into its two partial cells and an intervening grid
interval. The middle increment is identical in both paths. On
expanding the difference by Chen, every surviving term contains
a positive-degree boundary factor. Its ℓ^(p/i) norm for degree i
tends to zero by the local sums. All other factors are bounded
in their corresponding norms, using X_j for all middle increments.
Hölder gives convergence in ℓ^(p/k), uniformly in the partition.
This proves exactly continuous convergence of the sampled maps,
also for integral p.

Pulses. Let o be the trivial path, t_m = 2^(-m-1). On [0,t_m]
replace the given path by an out-and-back straight excursion along
the first generator peaking at t_{m+1}, retaining all increments
after t_m. For r in (0,1] use peak a = r/(B(1+d(o,x))) and use
the same formula for all real r for continuity. For a ≤ 1 positive,
the variation distance on the initial interval of this signature
from o is ≤ C a. The fixed-cut estimate bounds the change by

  C' (1+d(o,x)) (a + d_[0,t_m](x,o)).

Choose B ≥ max(1,4C'). The second summand after multiplication
tends to zero locally at each path, in the precise sense of
pulses, by the triangle inequality and shrinking local variation.
For level k of the marker use the first spatial coordinate of z
at t_k multiplied by B(2+d(o,z)). This tends locally to zero for
the same reason. At k=m the marker is zero, for k>m it is positive,
and at m+1 it is at least r whenever d(x,z) ≤ 1, since then
2+d(o,z) ≥ 1+d(o,x). This verifies the last input. All these
constructions use increments and avoid pointwise path products.

The formal proof starts with those metric properties. Extend the
sample coordinates by Tietze from a closed copy in a metric space.
Interpolate successive extensions using continuous distances to
their graphs. The index stabilizes off the copy and tends to
infinity near it. For discrete approximation insert a different
pulse index on each compact image, with height controlled by a
Lipschitz minorant of the given tolerance. The markers separate
the images and rule out any accumulation from unbounded indices.
-/

namespace OMA.S_mo_337031

open Set Filter Function Metric Topology
open scoped Classical

noncomputable section

/-! ## Distances to the graphs of consecutive extensions -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def graphDist (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) : ℝ :=
  infDist (y, F n y, F (n+1) y)
    (range fun x => (e x, F n (e x), F (n+1) (e x)))

def gauge (e : X → Y) (F : ℕ → Y → X) : ℕ → Y → ℝ
  | 0, y => graphDist e F 0 y
  | n+1, y => 2 * gauge e F n y + ((n:ℝ)+2) * graphDist e F (n+1) y

variable {e : X → Y} {F : ℕ → Y → X}

lemma continuousGraph (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (graphDist e F n) :=
  (continuous_infDist_pt _).comp (continuous_id.prodMk ((hF n).prodMk (hF (n+1))))

lemma continuousGauge (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (gauge e F n) := by
  induction n with
  | zero => exact continuousGraph hF 0
  | succ n ih =>
    simp only [gauge]
    exact (continuous_const.mul ih).add (continuous_const.mul (continuousGraph hF _))

lemma gaugeOn (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (x : X) : gauge e F n (e x) = 0 := by
  have hh : ∀ m, graphDist e F m (e x) = 0 := fun m =>
    infDist_zero_of_mem (mem_range_self x)
  induction n with
  | zero => exact hh 0
  | succ n ih => simp [gauge, ih, hh]

lemma gaugeNonneg (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) : 0 ≤ gauge e F n y := by
  have h : ∀ m, 0 ≤ graphDist e F m y := fun _ => infDist_nonneg
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [gauge]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (h _))

lemma gaugeLower (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) :
    ((n:ℝ)+1) * graphDist e F n y ≤ gauge e F n y := by
  cases n with
  | zero => simp [gauge]
  | succ n =>
    rw [gauge]
    push_cast
    rw [show (n:ℝ) + 1 + 1 = n + 2 by ring]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (gaugeNonneg _ _ _ _))

lemma gaugeDouble (e : X → Y) (F : ℕ → Y → X) (n : ℕ) (y : Y) :
    2 * gauge e F n y ≤ gauge e F (n+1) y := by
  rw [gauge]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (show 0 ≤ graphDist e F (n+1) y from
    infDist_nonneg))

end

/-! ## Crossing the threshold away from the embedded set -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable [Nonempty X] {e : X → Y} {F : ℕ → Y → X}

lemma largeGauge (he : IsClosedEmbedding e) {y : Y} (hy : y ∉ range e) (F : ℕ → Y → X) :
    ∃ n, 2 < gauge e F n y := by
  have hpos := (he.isClosed_range.notMem_iff_infDist_pos (range_nonempty e)).mp hy
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / infDist y (range e))
  have hg : infDist y (range e) ≤ graphDist e F n y := by
    apply (le_infDist (range_nonempty _)).mpr
    rintro _ ⟨x, rfl⟩
    rw [Prod.dist_eq]
    exact (infDist_le_dist_of_mem (mem_range_self x)).trans (le_max_left _ _)
  refine ⟨n, lt_of_lt_of_le ?_ (gaugeLower _ _ _ _)⟩
  have hl : 2 < ((n:ℝ)+1) * infDist y (range e) := by
    exact (div_lt_iff₀ hpos).mp (hn.trans (by linarith))
  exact hl.trans_le (mul_le_mul_of_nonneg_left hg (by positivity))

lemma nearGraph {y : Y} {n : ℕ} (h : gauge e F n y < 2) {r : ℝ} (hr : 0 < r)
    (hn : 2 / r < (n:ℝ)) :
    ∃ z, dist y (e z) < r ∧ dist (F n y) (F n (e z)) < r ∧
      dist (F (n+1) y) (F (n+1) (e z)) < r := by
  have hu : graphDist e F n y < r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) + 1 by positivity)
    exact ((gaugeLower _ _ _ _).trans_lt h).trans
      ((div_lt_iff₀ hr).mp (hn.trans (by linarith)))
  unfold graphDist at hu
  obtain ⟨_, ⟨z, rfl⟩, hdist⟩ := (infDist_lt_iff (range_nonempty _)).mp hu
  simp only [Prod.dist_eq, max_lt_iff] at hdist
  exact ⟨z,hdist⟩

lemma crossing {a : ℕ → ℝ} {N : ℕ} (hN : a N < 2) (hu : ∃ k, N ≤ k ∧ 2 ≤ a k) :
    ∃ m ≥ N, a m < 2 ∧ 2 ≤ a (m+1) := by
  let k := Nat.find hu
  have hk : N ≤ k ∧ 2 ≤ a k := Nat.find_spec hu
  have hn : N < k := lt_of_le_of_ne hk.1 (fun hh => (not_le_of_gt hN) (hh.symm ▸ hk.2))
  refine ⟨k-1, by omega, ?_, by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hk.2⟩
  by_contra! hle
  exact Nat.find_min hu (by change k-1 < k; omega) ⟨by omega, hle⟩

end

/-! ## Interpolation that stabilizes locally -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def patch (e : X → Y) (F : ℕ → Y → X) (s : X → X → ℝ → X) : ℕ → Y → X
  | 0, y => F 0 y
  | n+1, y => s (patch e F s n y) (F (n+1) y) (2 - gauge e F n y)

variable {e : X → Y} {F : ℕ → Y → X} {s : X → X → ℝ → X}

lemma patchContinuous (hs : splicing s) (hF : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (patch e F s n) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    exact hs.1.comp (ih.prodMk ((hF _).prodMk (continuous_const.sub (continuousGauge hF n))))

lemma patchActive (hs : splicing s) {y : Y} {n : ℕ} (ha : gauge e F n y < 2) :
    patch e F s n y = F n y := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [patch]
    apply hs.2.2.1
    linarith [gaugeDouble e F n y]

lemma gaugeMono (e : X → Y) (F : ℕ → Y → X) (y : Y) :
    Monotone (fun n => gauge e F n y) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (show gauge e F n y ≤ 2 * gauge e F n y by
    linarith [gaugeNonneg e F n y]).trans (gaugeDouble _ _ _ _)

lemma patchStable (hs : splicing s) {y : Y} {n : ℕ} (ha : 2 ≤ gauge e F n y)
    {k : ℕ} (hk : n ≤ k) : patch e F s k y = patch e F s n y := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hh : 2 ≤ gauge e F k y := ha.trans (gaugeMono e F y hk)
    rw [patch, hs.2.1 _ _ _ (by linarith), ih]

lemma stitch [Nonempty X] (he : IsClosedEmbedding e) (F : ℕ → Y → X)
    (hs : splicing s) :
    ∃ r : Y → X, LeftInverse r e ∧
      ∀ y n, 2 ≤ gauge e F n y → r y = patch e F s n y := by
  have h : ∀ y, ∃ x, (∀ z, e z = y → x = z) ∧
      (∀ n, 2 ≤ gauge e F n y → x = patch e F s n y) := by
    intro y
    by_cases hy : y ∈ range e
    · obtain ⟨z, rfl⟩ := hy
      refine ⟨z, fun t ht => he.injective ht.symm, fun n hn => ?_⟩
      rw [gaugeOn] at hn
      norm_num at hn
    · obtain ⟨m, hm⟩ := largeGauge he hy F
      refine ⟨patch e F s m y, fun z hz => (hy ⟨z,hz⟩).elim, fun n hn => ?_⟩
      rcases le_total m n with hh|hh
      · exact (patchStable hs hm.le hh).symm
      · exact patchStable hs hn hh
  choose r hr using h
  exact ⟨r, fun x => (hr (e x)).1 x rfl, fun y => (hr y).2⟩

end

/-! ## Continuity at the embedded set -/

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {e : X → Y} {F : ℕ → Y → X} {s : X → X → ℝ → X}
    {r : Y → X}

lemma inverseRadius (he : IsClosedEmbedding e) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ z, dist (e z) (e x) < b → dist z x < ε := by
  have h : ∀ᶠ z in 𝓝 x, dist z x < ε := ball_mem_nhds x hε
  rw [he.isInducing.nhds_eq_comap x, eventually_comap, Metric.eventually_nhds_iff] at h
  obtain ⟨b, hb, hu⟩ := h
  exact ⟨b,hb,fun z hz => hu hz z rfl⟩

lemma patchNear [Nonempty X] (he : IsClosedEmbedding e) (hF : ∀ n, Continuous (F n))
    (hs : splicing s) (hir : LeftInverse r e)
    (hr : ∀ y n, 2 ≤ gauge e F n y → r y = patch e F s n y)
    (x : X) (hconv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ z, dist z x < δ → dist (F n (e z)) x < ε) :
    ContinuousAt r (e x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [hir x]
  obtain ⟨a, ha, hmix⟩ := hs.2.2.2 x ε hε
  obtain ⟨δ, hδ, k, hk⟩ := hconv (a/2) (half_pos ha)
  obtain ⟨b, hb, hb'⟩ := inverseRadius he x (lt_min hδ hε)
  let t := min (a/2) (b/2)
  have ht : 0 < t := lt_min (half_pos ha) (half_pos hb)
  obtain ⟨j, hj⟩ := exists_nat_gt (2/t)
  let N := max k j
  have hg : ∀ᶠ y in 𝓝 (e x), gauge e F N y < 2 :=
    (isOpen_lt (continuousGauge hF N) continuous_const).mem_nhds
      (show gauge e F N (e x) < 2 by simp [gaugeOn])
  have hy : ∀ᶠ y in 𝓝 (e x), dist y (e x) < b/2 := ball_mem_nhds _ (half_pos hb)
  filter_upwards [hg,hy] with y hgy hdy
  by_cases hey : y ∈ range e
  · obtain ⟨z, rfl⟩ := hey
    rw [hir z]
    exact lt_of_lt_of_le (hb' z (by linarith)) (min_le_right _ _)
  obtain ⟨p, hp⟩ := largeGauge he hey F
  have hcross : ∃ n, N ≤ n ∧ 2 ≤ gauge e F n y :=
    ⟨max N p, le_max_left _ _, hp.le.trans (gaugeMono e F y (le_max_right _ _))⟩
  obtain ⟨m, hm, hlow, hhigh⟩ := crossing (a := fun i => gauge e F i y) hgy hcross
  have hjm : j ≤ m := (le_max_right k j).trans hm
  have hkm : k ≤ m := (le_max_left k j).trans hm
  obtain ⟨z, hz, h₁, h₂⟩ := nearGraph hlow ht (hj.trans_le (by exact_mod_cast hjm))
  have hzx : dist z x < δ := by
    have hz' := hz.trans_le (min_le_right _ _)
    apply lt_of_lt_of_le (hb' z ?_) (min_le_left _ _)
    exact lt_of_le_of_lt (dist_triangle_left _ _ y) (by linarith)
  rw [hr y (m+1) hhigh, patch, patchActive hs hlow]
  apply hmix
  · exact (dist_triangle _ (F m (e z)) _).trans_lt (by
      linarith [h₁.trans_le (min_le_left _ _), hk m hkm z hzx])
  · exact (dist_triangle _ (F (m+1) (e z)) _).trans_lt (by
      linarith [h₂.trans_le (min_le_left _ _), hk (m+1) (by omega) z hzx])

end

/-! ## The absolute retract condition -/

section

variable {X : Type} [MetricSpace X] [Nonempty X]

lemma retractOfSampling {read : ℕ → X → ℕ → ℝ} {draw : ℕ → (ℕ → ℝ) → X}
    {s : X → X → ℝ → X} (h : sampled read draw) (hs : splicing s) :
    absoluteRetract X := by
  intro Y _ e he
  have ext : ∀ n : ℕ, ∃ g : C(Y, ℕ → ℝ), ∀ x, g (e x) = read n x := by
    intro n
    obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' he
      (⟨read n, h.1 n⟩ : C(X, ℕ → ℝ))
    exact ⟨g, fun x => congrFun hg x⟩
  choose g hg using ext
  let F := fun (n : ℕ) (y : Y) => draw n (g n y)
  have hF : ∀ n, Continuous (F n) := fun n => (h.2.1 n).comp (g n).continuous
  obtain ⟨r, hir, hr⟩ := stitch he F hs
  refine ⟨r, continuous_iff_continuousAt.mpr ?_, hir⟩
  intro y
  by_cases hy : y ∈ range e
  · obtain ⟨x,rfl⟩ := hy
    apply patchNear he hF hs hir hr
    simpa only [F, hg] using h.2.2 x
  obtain ⟨n, hn⟩ := largeGauge he hy F
  apply (patchContinuous (e := e) hs hF n).continuousAt.congr
  have hu : ∀ᶠ z in 𝓝 y, 2 < gauge e F n z :=
    (isOpen_lt continuous_const (continuousGauge hF n)).mem_nhds hn
  filter_upwards [hu] with z hz
  exact (hr z n hz.le).symm

end

/-! ## A positive Lipschitz minorant of the error allowance -/

section

variable {X : Type} [MetricSpace X]

lemma positiveControl {ε : X → ℝ} (he : Continuous ε) (hp : ∀ x, 0 < ε x) :
    ∃ r : X → ℝ, Continuous r ∧ (∀ x, 0 < r x) ∧ (∀ x, r x ≤ 1) ∧
      (∀ x, r x ≤ ε x) ∧ ∀ x y, r x ≤ r y + dist x y := by
  let S := {p : X × ℝ | p.2 = ε p.1}
  have hS : IsClosed S := isClosed_eq continuous_snd (he.comp continuous_fst)
  have hin : ∀ x, (x, ε x) ∈ S := fun _ => rfl
  let r := fun x => min 1 (infDist (x,(0:ℝ)) S)
  have hc : Continuous r :=
    continuous_const.min ((continuous_infDist_pt S).comp (continuous_id.prodMk continuous_const))
  refine ⟨r,hc,?_,fun _ => min_le_left _ _,?_,?_⟩
  · intro x
    apply lt_min (by norm_num)
    apply (hS.notMem_iff_infDist_pos ⟨_,hin x⟩).mp
    exact fun hh => (hp x).ne hh
  · intro x
    refine (min_le_right _ _).trans ((infDist_le_dist_of_mem (hin x)).trans ?_)
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (hp x), max_eq_right (hp x).le] using le_refl (ε x)
  intro x y
  have hh : infDist (x,(0:ℝ)) S ≤ infDist (y,0) S + dist x y := by
    simpa [Prod.dist_eq] using
      (infDist_le_infDist_add_dist (s := S) (x := (x, (0:ℝ))) (y := (y,0)))
  dsimp [r]
  rcases le_total 1 (infDist (y,(0:ℝ)) S) with ht|ht
  · rw [min_eq_left ht]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right dist_nonneg)
  · rw [min_eq_right ht]
    exact (min_le_right _ _).trans hh

end

/-! ## Compact families and distinct pulse times -/

section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma compactSmall (h : pulses put level) (hc : Continuous r) (hp : ∀ x, 0 < r x)
    (hb : ∀ x, r x ≤ 1) {S : Set X} (hS : IsCompact S) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ S, dist (put m x (r x)) x < r x / 2 := by
  apply hS.induction_on (p := fun T =>
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ T, dist (put m x (r x)) x < r x / 2)
  · exact ⟨0,fun _ _ _ hx => (notMem_empty _ hx).elim⟩
  · intro s t hst ht
    obtain ⟨N,hN⟩ := ht
    exact ⟨N,fun m hm x hx => hN m hm x (hst hx)⟩
  · rintro s t ⟨N,hN⟩ ⟨M,hM⟩
    refine ⟨max N M,fun m hm z hz => ?_⟩
    exact hz.elim (hN m ((le_max_left _ _).trans hm) z)
      (hM m ((le_max_right _ _).trans hm) z)
  intro x _
  obtain ⟨d,hd,N,hN⟩ := h.2.2 x (r x/8) (by linarith [hp x])
  let V := ball x d ∩ {y | r x / 2 < r y}
  have hv : V ∈ 𝓝[S] x := mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ hd) ((isOpen_lt continuous_const hc).mem_nhds
    (show r x / 2 < r x from half_lt_self (hp x))))
  refine ⟨V,hv,N,fun m hm y hy => ?_⟩
  have hxy : r x / 2 < r y := hy.2
  exact ((hN m hm y hy.1).2 (r y) (hp y) (hb y)).trans_lt (by linarith)

lemma differentPulses (h : pulses put level) (hp : ∀ x, 0 < r x) (hb : ∀ x, r x ≤ 1)
    {m n : ℕ} (x y : X) (heq : put m x (r x) = put n y (r y)) : m = n := by
  have hx := h.2.1 m x _ (hp x) (hb x)
  have hy := h.2.1 n y _ (hp y) (hb y)
  rcases lt_trichotomy m n with hlt|he|hgt
  · have hpos := hx.2.1 n hlt
    rw [heq, hy.1] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact he
  · have hpos := hy.2.1 m hgt
    rw [← heq, hx.1] at hpos
    exact (lt_irrefl _ hpos).elim

end

/-! ## No accumulation from unbounded indices -/

section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma pulseEscape (h : pulses put level) (hp : ∀ x, 0 < r x) (hb : ∀ x, r x ≤ 1)
    (hlip : ∀ x y, r x ≤ r y + dist x y) (x : X) :
    ∃ b > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ y, dist (put m y (r y)) y < r y / 2 →
      b ≤ dist (put m y (r y)) x := by
  obtain ⟨d,hd,N,hN⟩ := h.2.2 x (r x/4) (by linarith [hp x])
  refine ⟨min d (r x/4),lt_min hd (by linarith [hp x]),N,?_⟩
  intro m hm y hclose
  by_contra! hnear
  let z := put m y (r y)
  have hzx : dist z x < d := hnear.trans_le (min_le_left _ _)
  have hzx' : dist z x < r x/4 := hnear.trans_le (min_le_right _ _)
  have hpeak : r y ≤ level (m+1) z := (h.2.1 m y _ (hp y) (hb y)).2.2 (by linarith [hb y])
  have hlow := (hN (m+1) (by omega) z hzx).1
  have hy : dist z y < r y / 2 := hclose
  linarith [hlip x y, dist_triangle_left x y z, hp x]

lemma discreteImages {K : ℕ → Type} [∀ n, TopologicalSpace (K n)]
    [∀ n, CompactSpace (K n)] (g : ∀ n, K n → X) (hg : ∀ n, Continuous (g n))
    (hd : ∀ i j, ∀ u : K i, ∀ v : K j, g i u = g j v → i = j)
    (ht : ∀ x, ∃ b > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ u : K i, b ≤ dist (g i u) x) :
    ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
      dist (g i u) x < δ → dist (g j v) x < δ → i = j := by
  intro x
  obtain ⟨b,hb,N,hN⟩ := ht x
  have hfin : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, y ∈ range (g i) → x ∈ range (g i) := by
    rw [Finset.eventually_all]
    intro i _
    by_cases hx : x ∈ range (g i)
    · exact Eventually.of_forall fun _ _ => hx
    have hy : ∀ᶠ y in 𝓝 x, y ∉ range (g i) :=
      (isCompact_range (hg i)).isClosed.isOpen_compl.mem_nhds hx
    exact hy.mono (fun _ hy hh => (hy hh).elim)
  obtain ⟨a,ha,hu⟩ := Metric.eventually_nhds_iff.mp hfin
  have hhit : ∀ i, ∀ u : K i, dist (g i u) x < min b a → x ∈ range (g i) := by
    intro i u hi
    have hil : i < N := lt_of_not_ge fun hge =>
      (not_lt_of_ge (hN i hge u)) (hi.trans_le (min_le_left _ _))
    exact hu (hi.trans_le (min_le_right _ _)) i (Finset.mem_range.mpr hil) (mem_range_self _)
  refine ⟨min b a,lt_min hb ha,fun i j u v hi hj => ?_⟩
  obtain ⟨u',hu'⟩ := hhit i u hi
  obtain ⟨v',hv'⟩ := hhit j v hj
  exact hd i j u' v' (hu'.trans hv'.symm)

end

/-! ## Discrete approximation with arbitrary compact domains -/

section

variable {X : Type} [MetricSpace X] {put : ℕ → X → ℝ → X} {level : ℕ → X → ℝ}
  {r : X → ℝ}

lemma approximateByPulses (h : pulses put level) : discreteApprox X := by
  intro K _ _ f hf ε he hε
  obtain ⟨r,hc,hp,hb,hr,hlip⟩ := positiveControl he hε
  choose N hN using fun i => compactSmall h hc hp hb (isCompact_range (hf i))
  let m := fun i => Nat.pair (N i) i
  let g := fun i (u : K i) => put (m i) (f i u) (r (f i u))
  have hg : ∀ i, Continuous (g i) := fun i =>
    (h.1 (m i)).comp ((hf i).prodMk (hc.comp (hf i)))
  have hsmall : ∀ i, ∀ u : K i, dist (g i u) (f i u) < r (f i u) / 2 :=
    fun i u => hN i (m i) (Nat.left_le_pair _ _) _ (mem_range_self u)
  refine ⟨g, hg, fun i u =>
    ((hsmall i u).trans (half_lt_self (hp _))).trans_le (hr _), ?_⟩
  apply discreteImages g hg
  · intro i j u v hij
    have hsame : m i = m j := differentPulses h hp hb (f i u) (f j v) hij
    exact (Nat.pair_eq_pair.mp hsame).2
  intro x
  obtain ⟨b,hb',M,hM⟩ := pulseEscape h hp hb hlip x
  exact ⟨b,hb',M,fun i hi u => hM (m i) (hi.trans (Nat.right_le_pair _ _)) _ (hsmall i u)⟩

end

end

end OMA.S_mo_337031

open OMA.S_mo_337031

theorem OMA.solution : type_of% @OMA.S_mo_337031.main := by
  intro X _ _ _ _ read draw s put level hr hs hp
  exact ⟨retractOfSampling hr hs, approximateByPulses hp⟩
