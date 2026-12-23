import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1
import Mathlib

-- Reduction Erdos103.erdos_103.variants.two_le.R1.H2.R2 of step Erdos103.erdos_103.variants.two_le.R1.H2
-- Credit: @NotAnonymous33

/-!
# Directional contacts and exchange of whole patches

Orient each unit edge uphill in direction u and each diameter edge weakly
downhill. A proper closed set of vertices can translate for small positive
times, even in the presence of tangential unit contacts. On one cross-pair
the new distance escapes any finite spectrum. This gives infinitely many
classes whenever the directed graph fails to be strongly connected.

The same argument applies after replacing k sites by a feasible k-point
patch. For a fixed direction, count old points that must be discarded
because they obstruct the patch either initially or under translation.
If k < n, having at most k such points suffices. The patch need not be
a subset of the original packing.
-/

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical ENNReal Topology

namespace OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2

-- The next three lemmas are due to @tamoghnokandar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos103.erdos_103.variants.two_le.R1.H2.R1.lean#L51-L55 (via LTS Wiki)
theorem sep_dist {n : ℕ} {B : Finset ℝ²} (hB : B ∈ separatedSets n) {x y : ℝ²}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : 1 ≤ dist x y := by
  have hh := hB.2 hx hy hxy
  change (1:ℝ≥0∞) ≤ edist x y at hh
  rwa [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos103.erdos_103.variants.two_le.R1.H2.R1.lean#L57-L63 (via LTS Wiki)
theorem mk_sep {n : ℕ} {B : Finset ℝ²} (hc : B.card = n)
    (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) : B ∈ separatedSets n := by
  refine ⟨hc,?_⟩
  intro x hx y hy hxy
  change (1:ℝ≥0∞) ≤ edist x y
  rw [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  exact h x hx y hy hxy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos103.erdos_103.variants.two_le.R1.H2.R1.lean#L151-L157 (via LTS Wiki)
theorem dist_move_sq (p q v : ℝ²) (t : ℝ) :
    dist (p + t • v) q ^ 2
      = dist p q ^ 2 - 2 * t * inner ℝ v (q - p) + t ^ 2 * ‖v‖ ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,show p + t • v - q = (p - q) + t • v by abel,
    norm_add_sq_real,norm_smul,inner_smul_right,show q - p = -(p - q) by abel,
    inner_neg_right,real_inner_comm v (p - q),Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- At a right-hand time near zero even a tangential unit contact opens.
For a diameter contact we need strictly positive inward projection. -/
theorem side_eventually (a b u : ℝ²) (hu : u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (0 < inner ℝ u (b-a) → dist (a + t • u) b < dist a b) ∧
      (inner ℝ u (b-a) ≤ 0 → dist a b < dist (a + t • u) b) := by
  have hn : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  by_cases h : 0 < inner ℝ u (b-a)
  · have hb : 0 < 2 * inner ℝ u (b-a) / ‖u‖ ^ 2 := by positivity
    filter_upwards [ht, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with t ht' hsmall
    refine ⟨fun _ => ?_, fun h' => (h.not_ge h').elim⟩
    have hdrop := mul_lt_mul_of_pos_left ((lt_div_iff₀ hn).mp hsmall) ht'
    have hd : dist (a + t • u) b ^ 2 < dist a b ^ 2 := by
      rw [dist_move_sq]
      linarith
    exact lt_of_not_ge fun he => hd.not_ge (pow_le_pow_left₀ dist_nonneg he 2)
  · filter_upwards [ht] with t ht'
    refine ⟨fun hi => (h hi).elim, fun hi => ?_⟩
    have hrise : dist a b ^ 2 < dist (a + t • u) b ^ 2 := by
      rw [dist_move_sq]
      have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * t by positivity) hi
      linarith [mul_pos (sq_pos_of_pos ht') hn]
    exact lt_of_not_ge fun he => hrise.not_ge (pow_le_pow_left₀ dist_nonneg he 2)

/-- The new cross-distance avoids an arbitrary prescribed value for all
sufficiently small positive times, even if the derivative is zero. -/
theorem avoid (a b u : ℝ²) (hu : u ≠ 0) (r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (a + t • u) b ≠ r := by
  by_cases he : dist a b = r
  · subst r
    filter_upwards [side_eventually a b u hu] with t ht
    rcases lt_or_ge 0 (inner ℝ u (b-a)) with hi | hi
    · exact (ht.1 hi).ne
    · exact (ht.2 hi).ne'
  · have hc : Continuous fun t : ℝ => dist (a + t • u) b := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using he :
      dist (a + (0 : ℝ) • u) b ≠ r)).filter_mono nhdsWithin_le_nhds

theorem cross_eventually (a b u : ℝ²) (hu : u ≠ 0) (D : ℝ)
    (hl : 1 ≤ dist a b) (hr : dist a b ≤ D)
    (hlo : dist a b = 1 → inner ℝ u (b-a) ≤ 0)
    (hhi : dist a b = D → 0 < inner ℝ u (b-a)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (a + t • u) b ∧ dist (a + t • u) b < D := by
  have hc : Continuous fun t : ℝ => dist (a + t • u) b := by fun_prop
  have lim : Tendsto (fun t : ℝ => dist (a + t • u) b) (𝓝[>] 0) (𝓝 (dist a b)) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply Eventually.and
  · rcases hl.eq_or_lt with he | h
    · filter_upwards [side_eventually a b u hu] with t ht
      exact he.trans_lt (ht.2 (hlo he.symm))
    · exact lim.eventually (eventually_gt_nhds h)
  · rcases hr.eq_or_lt with he | h
    · filter_upwards [side_eventually a b u hu] with t ht
      exact (ht.1 (hhi he)).trans_eq he
    · exact lim.eventually (eventually_lt_nhds h)

-- Adapted from the disconnected-cut construction in LTS declaration 851180.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos103.erdos_103.variants.two_le.R1.H2.R1.H2.R1.H2.R1.lean#L17-L129 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
/-- If a proper cut has no directed edge out, its first side can move.
One may prescribe *any* finite list of distances to avoid on the chosen pair. -/
theorem move_cut {n : ℕ} {A L R : Finset ℝ²} (hA : IsMinimiser n A)
    (hcover : L ∪ R = A) (hdisj : Disjoint L R) (hL : L.Nonempty) (hR : R.Nonempty)
    {u : ℝ²} (hu : u ≠ 0)
    (hcross : ∀ a ∈ L, ∀ b ∈ R,
      (dist a b = 1 → inner ℝ u (b-a) ≤ 0) ∧
      (dist a b = Metric.diam (A : Set ℝ²) → 0 < inner ℝ u (b-a)))
    (F : Finset ℝ) :
    ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F := by
  let D := Metric.diam (A : Set ℝ²)
  obtain ⟨x, hx⟩ := hL
  obtain ⟨y, hy⟩ := hR
  have hLeft (a : ℝ²) (ha : a ∈ L) : a ∈ A := by
    rw [← hcover]
    exact mem_union.mpr (Or.inl ha)
  have hRight (b : ℝ²) (hb : b ∈ R) : b ∈ A := by
    rw [← hcover]
    exact mem_union.mpr (Or.inr hb)
  have hFeas : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ L, ∀ b ∈ R,
      1 < dist (a + t • u) b ∧ dist (a + t • u) b < D := by
    rw [Finset.eventually_all]
    intro a ha
    rw [Finset.eventually_all]
    intro b hb
    have hab : a ≠ b := fun he => disjoint_left.mp hdisj ha (he.symm ▸ hb)
    exact cross_eventually a b u hu D (sep_dist hA.1 (hLeft a ha) (hRight b hb) hab)
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hLeft a ha) (hRight b hb))
      (hcross a ha b hb).1 (hcross a ha b hb).2
  have hFresh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ r ∈ F, dist (x + t • u) y ≠ r := by
    rw [Finset.eventually_all]
    exact fun r _ => avoid x y u hu r
  obtain ⟨t, hs, ht⟩ := (hFeas.and hFresh).exists
  let v := t • u
  let L' := L.image fun a => a + v
  let B := L' ∪ R
  have hdisj' : Disjoint L' R := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    have h := (hs u hu (u + v) hb).1
    rw [dist_self] at h
    linarith
  have hCard : B.card = n := by
    have hAdd : Function.Injective (fun a : ℝ² => a + v) := fun _ _ heq => add_right_cancel heq
    change (L' ∪ R).card = n
    rw [card_union_of_disjoint hdisj']
    change (L.image (fun a => a + v)).card + R.card = n
    rw [card_image_of_injective _ hAdd, ← card_union_of_disjoint hdisj, hcover]
    exact hA.1.1
  have hOld (a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
      1 ≤ dist a b ∧ dist a b ≤ D :=
    ⟨sep_dist hA.1 ha hb hne, Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb⟩
  have hNew (a : ℝ²) (ha : a ∈ B) (b : ℝ²) (hb : b ∈ B) (hne : a ≠ b) :
      1 ≤ dist a b ∧ dist a b ≤ D := by
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      rcases mem_union.mp hb with hb | hb
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
        have heq : dist (u + v) (w + v) = dist u w := by
          rw [dist_eq_norm, dist_eq_norm, show u + v - (w + v) = u - w by abel]
        rw [heq]
        exact hOld u w (hLeft u hu) (hLeft w hw) (fun h => hne (congrArg (fun z => z + v) h))
      · exact ⟨(hs u hu b hb).1.le, (hs u hu b hb).2.le⟩
    · rcases mem_union.mp hb with hb | hb
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
        rw [dist_comm a (w + v)]
        exact ⟨(hs w hw a ha).1.le, (hs w hw a ha).2.le⟩
      · exact hOld a b (hRight a ha) (hRight b hb) hne
  have hSep : B ∈ separatedSets n := mk_sep hCard (fun a ha b hb hne => (hNew a ha b hb hne).1)
  have hDiam : Metric.diam (B : Set ℝ²) ≤ D := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro a ha b hb
    by_cases heq : a = b
    · rw [heq, dist_self]
      exact Metric.diam_nonneg
    · exact (hNew a ha b hb heq).2
  refine ⟨B, ⟨hSep, fun X hX => hDiam.trans (hA.2 hX)⟩, x + v, ?_, y, ?_, ?_⟩
  · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x, hx, rfl⟩))
  · exact mem_union.mpr (Or.inr hy)
  · exact fun hm => ht _ hm rfl

-- Compare the finite-family induction in LTS Wiki declaration 42002.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos103.erdos_103.variants.two_le.R1.H2.R1.H2.R1.H1.lean#L81-L120 (via LTS Wiki)
theorem symm_congr {A B : Finset ℝ²} (hAB : Congruent A B) : Congruent B A := by
  obtain ⟨e, he⟩ := hAB
  refine ⟨e.symm, ?_⟩
  rw [← he, Set.image_image]
  simp

theorem fresh_family {n : ℕ}
    (hf : ∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F)
    (m : ℕ) :
    ∃ S : Finset (Finset ℝ²), S.card = m ∧ (∀ A ∈ S, IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B := by
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨S, hcard, hmin, hpair⟩ := ih
    let F := S.biUnion fun X => (X ×ˢ X).image fun p => dist p.1 p.2
    obtain ⟨B, hB, s, hs, z, hz, hd⟩ := hf F
    have hnew : ∀ A ∈ S, ¬ Congruent A B := by
      rintro A hA ⟨e, he⟩
      have hs' : s ∈ e '' (A : Set ℝ²) := by rw [he]; exact hs
      have hz' : z ∈ e '' (A : Set ℝ²) := by rw [he]; exact hz
      obtain ⟨x, hx, rfl⟩ := hs'
      obtain ⟨y, hy, rfl⟩ := hz'
      apply hd
      exact mem_biUnion.mpr ⟨A, hA, mem_image.mpr
        ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, (e.isometry.dist_eq x y).symm⟩⟩
    have hb : B ∉ S := fun h => hnew B h ⟨IsometryEquiv.refl _, Set.image_id _⟩
    refine ⟨insert B S, by rw [card_insert_of_notMem hb, hcard], ?_, ?_⟩
    · intro X hX
      rcases mem_insert.mp hX with rfl | h
      · exact hB
      · exact hmin X h
    · intro X hX Y hY hne
      rcases mem_insert.mp hX with rfl | hx <;> rcases mem_insert.mp hY with rfl | hy
      · exact (hne rfl).elim
      · exact fun h => hnew Y hy (symm_congr h)
      · exact hnew X hx
      · exact hpair X hx Y hy hne

theorem fresh_top {n : ℕ}
    (hf : ∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F) :
    h n = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro m
  obtain ⟨S, rfl, hS⟩ := fresh_family hf m
  exact le_iSup_of_le S (le_iSup_of_le hS le_rfl)

theorem fresh_two {n : ℕ}
    (hf : ∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F) :
    ∃ A B, IsMinimiser n A ∧ IsMinimiser n B ∧ ¬ Congruent A B := by
  obtain ⟨S, hc, hs, hp⟩ := fresh_family hf 2
  obtain ⟨A, ha, B, hb, hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  exact ⟨A, B, hs A ha, hs B hb, hp A ha B hb hne⟩

theorem fresh_of_unreachable {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A)
    {u : ℝ²} (hu : u ≠ 0) {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : ¬ Relation.ReflTransGen (fun a b : ℝ² => a ∈ A ∧ b ∈ A ∧
        ((dist a b = 1 ∧ 0 < inner ℝ u (b-a)) ∨
         (dist a b = Metric.diam (A : Set ℝ²) ∧ inner ℝ u (b-a) ≤ 0))) x y) :
    ∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F := by
  let step := fun a b : ℝ² => a ∈ A ∧ b ∈ A ∧
        ((dist a b = 1 ∧ 0 < inner ℝ u (b-a)) ∨
         (dist a b = Metric.diam (A : Set ℝ²) ∧ inner ℝ u (b-a) ≤ 0))
  let L := A.filter (Relation.ReflTransGen step x)
  have hsub : L ⊆ A := filter_subset _ _
  have hl : x ∈ L := mem_filter.mpr ⟨hx, .refl⟩
  have hr : y ∈ A \ L := mem_sdiff.mpr ⟨hy, fun h => hxy (mem_filter.mp h).2⟩
  refine move_cut (L := L) (R := A \ L) hA (union_sdiff_of_subset hsub)
    disjoint_sdiff ⟨x,hl⟩ ⟨y,hr⟩ hu ?_
  intro a ha b hb
  have ha' := mem_filter.mp ha
  have hb' := mem_sdiff.mp hb
  have hno : ¬ step a b := fun h => hb'.2 (mem_filter.mpr ⟨hb'.1, ha'.2.tail h⟩)
  constructor
  · exact fun hd => le_of_not_gt fun hi => hno ⟨ha'.1, hb'.1, Or.inl ⟨hd,hi⟩⟩
  · exact fun hd => lt_of_not_ge fun hi => hno ⟨ha'.1, hb'.1, Or.inr ⟨hd,hi⟩⟩

/-- Every direction must give strong connectivity if there are only
finitely many congruence classes. -/
theorem strong_of_finite {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : h n ≠ ⊤)
    (u : ℝ²) (hu : u ≠ 0) (x : ℝ²) (hx : x ∈ A) (y : ℝ²) (hy : y ∈ A) :
    Relation.ReflTransGen (fun a b : ℝ² => a ∈ A ∧ b ∈ A ∧
        ((dist a b = 1 ∧ 0 < inner ℝ u (b-a)) ∨
         (dist a b = Metric.diam (A : Set ℝ²) ∧ inner ℝ u (b-a) ≤ 0))) x y := by
  by_contra hxy
  exact hf (fresh_top (fresh_of_unreachable hA hu hx hy hxy))

set_option maxHeartbeats 800000 in
/-- A probe patch P may overlap A. An old point blocks the probe if any initial
distance is illegal or some active distance obstructs the chosen translation.
At most |P| blockers suffice to produce arbitrarily many classes. -/
theorem exchange {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A)
    {P : Finset ℝ²} (hP : P.Nonempty) (hp : P.card < n)
    (hint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      1 ≤ dist p q ∧ dist p q ≤ Metric.diam (A : Set ℝ²))
    {u : ℝ²} (hu : u ≠ 0)
    (hcount : (A.filter fun b => ¬ ∀ a ∈ P,
        1 ≤ dist a b ∧ dist a b ≤ Metric.diam (A : Set ℝ²) ∧
        (dist a b = 1 → inner ℝ u (b-a) ≤ 0) ∧
        (dist a b = Metric.diam (A : Set ℝ²) → 0 < inner ℝ u (b-a))).card ≤ P.card) :
    ∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧ ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F := by
  let D := Metric.diam (A : Set ℝ²)
  let ok := fun b : ℝ² => ∀ a ∈ P,
        1 ≤ dist a b ∧ dist a b ≤ D ∧
        (dist a b = 1 → inner ℝ u (b-a) ≤ 0) ∧ (dist a b = D → 0 < inner ℝ u (b-a))
  let N := A.filter (fun b => ¬ ok b)
  have hc : A.card = n := hA.1.1
  have hn : N ⊆ A := filter_subset _ _
  obtain ⟨T, hnt, hta, ht⟩ := exists_subsuperset_card_eq hn hcount (hp.le.trans hc.ge)
  let R := A \ T
  have hr : R.card = n - P.card := by rw [show R = A \ T from rfl, card_sdiff_of_subset hta, hc, ht]
  have hrpos : R.Nonempty := card_pos.mp (by omega)
  have hsub : R ⊆ A := sdiff_subset
  have hgood : ∀ b ∈ R, ok b := by
    intro b hb
    by_contra h
    exact (mem_sdiff.mp hb).2 (hnt (mem_filter.mpr ⟨hsub hb,h⟩))
  have hd : Disjoint P R := by
    apply disjoint_left.mpr
    intro a ha hb
    have hh := (hgood a hb a ha).1
    norm_num at hh
  let X := P ∪ R
  have hx : X.card = n := by
    change (P ∪ R).card = n
    rw [card_union_of_disjoint hd, hr]
    omega
  have bounds (a : ℝ²) (ha : a ∈ X) (b : ℝ²) (hb : b ∈ X) (hne : a ≠ b) :
      1 ≤ dist a b ∧ dist a b ≤ D := by
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hint a ha b hb hne
    · exact ⟨(hgood b hb a ha).1, (hgood b hb a ha).2.1⟩
    · rw [dist_comm]
      exact ⟨(hgood a ha b hb).1, (hgood a ha b hb).2.1⟩
    · exact ⟨sep_dist hA.1 (hsub ha) (hsub hb) hne,
        Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hsub ha) (hsub hb)⟩
  have hs : X ∈ separatedSets n := mk_sep hx (fun a ha b hb h => (bounds a ha b hb h).1)
  have he : Metric.diam (X : Set ℝ²) = D := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_) (hA.2 hs)
    intro a ha b hb
    by_cases heq : a = b
    · rw [heq, dist_self]
      exact Metric.diam_nonneg
    · exact (bounds a ha b hb heq).2
  have hX : IsMinimiser n X := ⟨hs, fun Y hY => he.le.trans (hA.2 hY)⟩
  refine move_cut hX rfl hd hP hrpos hu ?_
  intro a ha b hb
  rw [he]
  exact (hgood b hb a ha).2.2

/-- Finite multiplicity forces a strict surplus of blockers for every
direction and every nonempty probe smaller than the packing. -/
theorem surplus_of_finite {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : h n ≠ ⊤)
    {P : Finset ℝ²} (hP : P.Nonempty) (hp : P.card < n)
    (hint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      1 ≤ dist p q ∧ dist p q ≤ Metric.diam (A : Set ℝ²))
    {u : ℝ²} (hu : u ≠ 0) :
    P.card < (A.filter fun b => ¬ ∀ a ∈ P,
        1 ≤ dist a b ∧ dist a b ≤ Metric.diam (A : Set ℝ²) ∧
        (dist a b = 1 → inner ℝ u (b-a) ≤ 0) ∧
        (dist a b = Metric.diam (A : Set ℝ²) → 0 < inner ℝ u (b-a))).card := by
  exact lt_of_not_ge fun h => hf (fresh_top (exchange hA hP hp hint hu h))

/-- A boundary estimate independent of uniqueness. One route uses a square
grid competitor, then bounds the number of unit-separated extreme points
by the perimeter of the convex hull (or its coordinate variations). -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (A.filter fun x => ∃ y ∈ A, dist x y = Metric.diam (A : Set ℝ²)).card ^ 2 ≤ 64 * n

/-- The remaining case has few diameter endpoints, strong connectivity
in every direction, and strict excess of blockers for every oriented probe.
It suffices to find a competitor of no larger diameter outside this class
of congruent copies. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (A.filter fun x => ∃ y ∈ A, dist x y = Metric.diam (A : Set ℝ²)).card ^ 2 ≤ 64 * n →
    (∀ u : ℝ², u ≠ 0 → ∀ x ∈ A, ∀ y ∈ A,
      Relation.ReflTransGen (fun a b : ℝ² => a ∈ A ∧ b ∈ A ∧
        ((dist a b = 1 ∧ 0 < inner ℝ u (b-a)) ∨
         (dist a b = Metric.diam (A : Set ℝ²) ∧ inner ℝ u (b-a) ≤ 0))) x y) →
    (∀ P : Finset ℝ², P.Nonempty → P.card < n →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ dist p q ∧ dist p q ≤ Metric.diam (A : Set ℝ²)) →
      ∀ u : ℝ², u ≠ 0 →
        P.card < (A.filter fun b => ¬ ∀ a ∈ P,
          1 ≤ dist a b ∧ dist a b ≤ Metric.diam (A : Set ℝ²) ∧
          (dist a b = 1 → inner ℝ u (b-a) ≤ 0) ∧
          (dist a b = Metric.diam (A : Set ℝ²) → 0 < inner ℝ u (b-a))).card) →
    ∃ B ∈ separatedSets n, Metric.diam (B : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) ∧
      ¬ Congruent A B

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_variants_two_le_R1.H2 := by
  intro hbd hrigid
  filter_upwards [hbd,hrigid] with n hn hcase
  rintro ⟨A, hA⟩ _
  by_contra hno
  have hfinite : ¬ (∀ F : Finset ℝ, ∃ B, IsMinimiser n B ∧
      ∃ s ∈ B, ∃ z ∈ B, dist s z ∉ F) := fun h => hno (fresh_two h)
  have ex := hcase A hA (hn A hA)
    (fun _ hu _ hx _ hy => by
      by_contra hxy
      exact hfinite (fresh_of_unreachable hA hu hx hy hxy))
    (fun _ hP hp hint _ hu => lt_of_not_ge fun hle =>
      hfinite (exchange hA hP hp hint hu hle))
  obtain ⟨B, hB, hd, hne⟩ := ex
  exact hno ⟨A, B, hA, ⟨hB, fun Y hY => hd.trans (hA.2 hY)⟩, hne⟩

end OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2
