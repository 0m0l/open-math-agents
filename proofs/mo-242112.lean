import OMAStatements.S_mo_242112

/-!
Weighted division via finite circles

Reserve agent d. Subdivide the cake so that every agent values each cell
at most e. On the circle of cells, sample a starting cell for each other
agent with probability equal to its value to that agent. Nested segments
interrupt the enclosing agent's award. The first cell at which an agent
reaches its share ends its segment.

For an outer segment the insertion test depends only on the remaining
free cells. The probability of covering a fixed cell varies by at most
2e as the test cell varies. Comparing coverage of a start with coverage
of an arbitrary cell gives a lower bound for expected free mass. The
reserve gets these free cells. Two boundary marks per segment suffice.
Compactness removes the error while preserving the cut budget.
-/

namespace OMA.S_mo_242112

open MeasureTheory

noncomputable section
open scoped Classical
open Filter Topology

variable {n M : ℕ}

/- Each point is a whole grid cell. Both ends of a segment belong to it.
A singleton and even a full turn of M distinct cells are allowed. -/
def hops (a x : Fin M) : ℕ :=
  if a.val ≤ x.val then x.val - a.val else M - a.val + x.val

def seg (a b : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun x => hops a x ≤ hops a b

def preSeg (a b : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun x => hops a x < hops a b

def mass (v : Fin M → ℝ) (V : Finset (Fin M)) : ℝ := ∑ x ∈ V, v x

def award (S : Finset (Fin n)) (s b : Fin n → Fin M) (i : Fin n) : Finset (Fin M) :=
  (seg (s i) (b i)).filter fun x =>
    ∀ j ∈ S, j ≠ i → s j ∈ seg (s i) (b i) → x ∉ seg (s j) (b j)

def gaps (S : Finset (Fin n)) (s b : Fin n → Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun x => ∀ j ∈ S, x ∉ seg (s j) (b j)

/-- The nesting rule excludes both endpoints of the enclosing segment
from the inner segment. The last cell is essential for reaching the share.
This makes the first hit unambiguous even when some cells have value zero.
A successful family may use all the cells. -/
structure Good (w : Fin n → Fin M → ℝ) (q : Fin n → ℝ)
    (S : Finset (Fin n)) (s b : Fin n → Fin M) : Prop where
  nest : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → s j ∈ seg (s i) (b i) →
    s i ∉ seg (s j) (b j) ∧ b i ∉ seg (s j) (b j)
  hit : ∀ i ∈ S, q i ≤ mass (w i) (award S s b i)
  early : ∀ i ∈ S, mass (w i) ((award S s b i).erase (b i)) < q i

/-- An unsuccessful tuple contributes no free cells to the average. -/
def free (w : Fin n → Fin M → ℝ) (q : Fin n → ℝ)
    (S : Finset (Fin n)) (s : Fin n → Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun x => ∃ b, Good w q S s b ∧ x ∈ gaps S s b

/-- For active j, its segment must be outer and contain the test cell. -/
def covers (w : Fin n → Fin M → ℝ) (q : Fin n → ℝ)
    (S : Finset (Fin n)) (s : Fin n → Fin M) (j : Fin n) (x : Fin M) : Prop :=
  ∃ b, Good w q S s b ∧ s j ∈ gaps (S.erase j) s b ∧ x ∈ seg (s j) (b j)

def flag (P : Prop) : ℝ := if P then 1 else 0

structure Grid (w : Fin n → Fin M → ℝ) (e : ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ w i x
  small : ∀ i x, w i x ≤ e
  total : ∀ i, ∑ x, w i x = 1

variable {w : Fin n → Fin M → ℝ} {q : Fin n → ℝ} {e : ℝ}
  {S : Finset (Fin n)} {s b c : Fin n → Fin M} {i j : Fin n}

lemma mem_seg {a b x : Fin M} : x ∈ seg a b ↔ hops a x ≤ hops a b := by simp [seg]

lemma mem_preSeg {a b x : Fin M} : x ∈ preSeg a b ↔ hops a x < hops a b := by
  simp [preSeg]

lemma start_mem (a b : Fin M) : a ∈ seg a b := by simp [mem_seg, hops]

lemma hops_inj {a b c : Fin M} (h : hops a b = hops a c) : b = c := by
  unfold hops at h
  split_ifs at h <;> omega

lemma crosses {a b c d x : Fin M} (hx : x ∈ seg a b) (hy : x ∈ seg c d)
    (hn : a ∉ seg c d) : c ∈ seg a b := by
  simp only [mem_seg, hops] at hx hy hn ⊢
  split_ifs at * <;> omega

lemma inside_seg {a b c d x : Fin M} (hc : c ∈ seg a b) (hb : b ∉ seg c d)
    (hx : x ∈ seg c d) : x ∈ seg a b := by
  simp only [mem_seg, hops] at hc hb hx ⊢
  split_ifs at * <;> omega

lemma shorter {a b c d : Fin M} (hc : c ∈ seg a b)
    (hb : b ∉ seg c d) : hops c d < hops a b := by
  simp only [mem_seg, hops] at hc hb ⊢
  split_ifs at * <;> omega

lemma mem_gaps {x : Fin M} :
    x ∈ gaps S s b ↔ ∀ j ∈ S, x ∉ seg (s j) (b j) := by simp [gaps]

lemma mem_free {x : Fin M} :
    x ∈ free w q S s ↔ ∃ b, Good w q S s b ∧ x ∈ gaps S s b := by simp [free]

lemma mass_mono {v : Fin M → ℝ} (hv : ∀ x, 0 ≤ v x)
    {A B : Finset (Fin M)} (h : A ⊆ B) : mass v A ≤ mass v B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hv x

/-- If one endpoint is earlier, a strictly shorter nested segment must
also disagree. Otherwise the entire earlier award lies in the other
award before its last cell, contradicting the first-hit condition. -/
lemma earlier_end (hw : ∀ i x, 0 ≤ w i x)
    (hb : Good w q S s b) (hc : Good w q S s c) (hi : i ∈ S)
    (he : hops (s i) (b i) < hops (s i) (c i)) :
    ∃ j ∈ S, b j ≠ c j ∧ hops (s j) (b j) < hops (s i) (b i) := by
  by_contra! h
  apply (not_le_of_gt (hc.early i hi))
  refine (hb.hit i hi).trans (mass_mono (hw i) ?_)
  intro x hx
  obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
  have hlt := (mem_seg.mp hx).trans_lt he
  refine Finset.mem_erase.mpr ⟨fun hx' => hlt.ne (by rw [hx']), ?_⟩
  refine Finset.mem_filter.mpr ⟨mem_seg.mpr hlt.le, ?_⟩
  intro j hj hji hs hxj
  have hsj := crosses hx hxj (hc.nest i hi j hj hji hs).1
  obtain ⟨_, h₂⟩ := hb.nest i hi j hj hji hsj
  have heq : b j = c j := by
    by_contra hn
    exact (h j hj hn).not_gt (shorter hsj h₂)
  exact ha j hj hji hsj (heq.symm ▸ hxj)

/-- Two solutions agree on all the active endpoints. -/
theorem arc_unique {n M : ℕ} {w : Fin n → Fin M → ℝ} {q : Fin n → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) {S : Finset (Fin n)} {s b c : Fin n → Fin M}
    (hb : Good w q S s b) (hc : Good w q S s c) :
    ∀ i ∈ S, b i = c i := by
  intro l hl
  by_contra hn
  let D := S.filter fun i => b i ≠ c i
  let r := fun i => min (hops (s i) (b i)) (hops (s i) (c i))
  obtain ⟨i, hi, hm⟩ := D.exists_min_image r ⟨l, Finset.mem_filter.mpr ⟨hl, hn⟩⟩
  obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
  rcases lt_or_gt_of_ne (mt (hops_inj (a := s i)) hne) with he | he
  · obtain ⟨j, hj, hd, hjl⟩ := earlier_end hw hb hc hi he
    have h := hm j (Finset.mem_filter.mpr ⟨hj, hd⟩)
    dsimp [r] at h
    omega
  · obtain ⟨j, hj, hd, hjl⟩ := earlier_end hw hc hb hi he
    have h := hm j (Finset.mem_filter.mpr ⟨hj, hd.symm⟩)
    dsimp [r] at h
    omega

lemma free_eq (hw : ∀ i x, 0 ≤ w i x) (hb : Good w q S s b) :
    free w q S s = gaps S s b := by
  ext x
  rw [mem_free]
  constructor
  · rintro ⟨c, hc, hx⟩
    refine mem_gaps.mpr fun j hj => ?_
    rw [arc_unique hw hb hc j hj]
    exact mem_gaps.mp hx j hj
  · exact fun hx => ⟨b, hb, hx⟩

/-- A longest segment containing x is outer. Any other segment covering
x meets this one, so it cannot also be outer. -/
lemma good_count (hw : ∀ i x, 0 ≤ w i x) (hb : Good w q S s b) (x : Fin M) :
    (∑ j ∈ S, flag (covers w q S s j x)) = 1 - flag (x ∈ gaps S s b) := by
  have recover : ∀ j ∈ S, covers w q S s j x →
      s j ∈ gaps (S.erase j) s b ∧ x ∈ seg (s j) (b j) := by
    rintro j hj ⟨c, hc, hg, hx⟩
    refine ⟨mem_gaps.mpr fun i hi => ?_, ?_⟩
    · rw [arc_unique hw hb hc i (Finset.mem_of_mem_erase hi)]
      exact mem_gaps.mp hg i hi
    · rwa [arc_unique hw hb hc j hj]
  by_cases hg : x ∈ gaps S s b
  · have h : ∀ j ∈ S, ¬ covers w q S s j x :=
      fun j hj hc => mem_gaps.mp hg j hj (recover j hj hc).2
    rw [Finset.sum_eq_zero (fun j hj => show flag (covers w q S s j x) = 0 by
      simp [flag, h j hj])]
    simp [flag, hg]
  have hn : ∃ i ∈ S, x ∈ seg (s i) (b i) := by
    by_contra! h
    exact hg (mem_gaps.mpr h)
  obtain ⟨i, hi, hxi⟩ := hn
  obtain ⟨j, hj, hm⟩ := (S.filter fun a => x ∈ seg (s a) (b a)).exists_max_image
    (fun a => hops (s a) (b a)) ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
  have ho : s j ∈ gaps (S.erase j) s b := by
    refine mem_gaps.mpr ?_
    intro l hl hsl
    obtain ⟨hlj, hl⟩ := Finset.mem_erase.mp hl
    obtain ⟨_, h₂⟩ := hb.nest l hl j hj hlj.symm hsl
    have hxl : x ∈ seg (s l) (b l) := inside_seg hsl h₂ hx
    exact (hm l (Finset.mem_filter.mpr ⟨hl, hxl⟩)).not_gt (shorter hsl h₂)
  have hc : covers w q S s j x := ⟨b, hb, ho, hx⟩
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp [flag, hc, hg]
  · intro l hl hlj
    have hn : ¬ covers w q S s l x := by
      intro h
      obtain ⟨hol, hxl⟩ := recover l hl h
      exact mem_gaps.mp hol j (Finset.mem_erase.mpr ⟨hlj.symm, hj⟩)
        (crosses hx hxl (mem_gaps.mp ho l (Finset.mem_erase.mpr ⟨hlj, hl⟩)))
    simp [flag, hn]

/-- Pointwise cancellation, with both sides zero on unsuccessful starts. -/
theorem arc_balance {n M : ℕ} {w : Fin n → Fin M → ℝ} {q : Fin n → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (S : Finset (Fin n)) (s : Fin n → Fin M)
    (i : Fin n) (hi : i ∈ S) (x : Fin M) :
    flag (x ∈ free w q S s) =
      ∑ j ∈ S, (flag (covers w q S s j (s i)) - flag (covers w q S s j x)) := by
  by_cases h : ∃ b, Good w q S s b
  · obtain ⟨b, hb⟩ := h
    have hn : s i ∉ gaps S s b := fun hg => mem_gaps.mp hg i hi (start_mem _ _)
    rw [Finset.sum_sub_distrib, good_count hw hb, good_count hw hb, free_eq hw hb]
    simp [flag, hn]
  · have hf : x ∉ free w q S s := fun hx => h ((mem_free.mp hx).imp fun _ hy => hy.1)
    have hr : ∀ j y, ¬ covers w q S s j y := fun _ _ hy => h (hy.imp fun _ hz => hz.1)
    simp [flag, hf, hr]

lemma award_eq_on {s' b' : Fin n → Fin M}
    (hs : ∀ j ∈ S, s j = s' j) (hb : ∀ j ∈ S, b j = b' j) (hi : i ∈ S) :
    award S s b i = award S s' b' i := by
  unfold award
  rw [hs i hi, hb i hi]
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h l hl
    rw [← hs l hl, ← hb l hl]
    exact h l hl
  · intro h l hl
    rw [hs l hl, hb l hl]
    exact h l hl

lemma good_on {s' b' : Fin n → Fin M}
    (hs : ∀ j ∈ S, s j = s' j) (hb : ∀ j ∈ S, b j = b' j)
    (h : Good w q S s b) : Good w q S s' b' := by
  constructor
  · intro i hi j hj
    rw [← hs i hi, ← hs j hj, ← hb i hi, ← hb j hj]
    exact h.nest i hi j hj
  · intro i hi
    rw [← award_eq_on hs hb hi]
    exact h.hit i hi
  · intro i hi
    rw [← award_eq_on hs hb hi, ← hb i hi]
    exact h.early i hi

lemma free_on {s' : Fin n → Fin M} (hs : ∀ j ∈ S, s j = s' j) :
    free w q S s = free w q S s' := by
  ext x
  rw [mem_free, mem_free]
  constructor
  · rintro ⟨b, hg, hx⟩
    refine ⟨b, good_on hs (fun _ _ => rfl) hg, mem_gaps.mpr fun j hj => ?_⟩
    rw [← hs j hj]
    exact mem_gaps.mp hx j hj
  · rintro ⟨b, hg, hx⟩
    refine ⟨b, good_on (fun j hj => (hs j hj).symm) (fun _ _ => rfl) hg,
      mem_gaps.mpr fun j hj => ?_⟩
    rw [hs j hj]
    exact mem_gaps.mp hx j hj

/-- Deleting an outer segment leaves the remaining awards unchanged. -/
lemma award_erase (ho : s j ∈ gaps (S.erase j) s b) (hi : i ∈ S.erase j) :
    award S s b i = award (S.erase j) s b i := by
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h l hl
    exact h l (Finset.mem_of_mem_erase hl)
  · intro h l hl hli hsl
    by_cases he : l = j
    · subst l
      exact (mem_gaps.mp ho i hi hsl).elim
    exact h l (Finset.mem_erase.mpr ⟨he, hl⟩) hli hsl

/-- The new agent gets exactly the old free cells in its segment. -/
lemma outer_award (ho : s j ∈ gaps (S.erase j) s b) :
    award S s b j = gaps (S.erase j) s b ∩ seg (s j) (b j) := by
  ext x
  rw [award, Finset.mem_filter, Finset.mem_inter, mem_gaps]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨?_, hx⟩
    intro i hi hx'
    obtain ⟨hij, hi'⟩ := Finset.mem_erase.mp hi
    exact h i hi' hij (crosses hx hx' (mem_gaps.mp ho i hi)) hx'
  · rintro ⟨h, hx⟩
    exact ⟨hx, fun i hi hij _ => h i (Finset.mem_erase.mpr ⟨hij, hi⟩)⟩

lemma erase_end (V : Finset (Fin M)) (a z : Fin M) :
    (V ∩ seg a z).erase z = V ∩ preSeg a z := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_inter, mem_seg, mem_preSeg]
  constructor
  · rintro ⟨hn, hx, hl⟩
    exact ⟨hx, lt_of_le_of_ne hl (mt hops_inj hn)⟩
  · rintro ⟨hx, hl⟩
    exact ⟨fun h => hl.ne (by rw [h]), hx, hl.le⟩

lemma delete_outer (hj : j ∈ S) (hb : Good w q S s b) (ho : s j ∈ gaps (S.erase j) s b) :
    Good w q (S.erase j) s b ∧ b j ∈ gaps (S.erase j) s b := by
  constructor
  · refine ⟨fun i hi l hl => hb.nest i (Finset.mem_of_mem_erase hi)
        l (Finset.mem_of_mem_erase hl), ?_, ?_⟩
    · intro i hi
      rw [← award_erase ho hi]
      exact hb.hit i (Finset.mem_of_mem_erase hi)
    · intro i hi
      rw [← award_erase ho hi]
      exact hb.early i (Finset.mem_of_mem_erase hi)
  · refine mem_gaps.mpr fun i hi hx => ?_
    obtain ⟨hij, hi'⟩ := Finset.mem_erase.mp hi
    have hs := crosses (mem_seg.mpr le_rfl : b j ∈ seg (s j) (b j)) hx
      (mem_gaps.mp ho i hi)
    exact (hb.nest j hj i hi' hij hs).2 hx

lemma add_outer (hb : Good w q (S.erase j) s b)
    (ho : s j ∈ gaps (S.erase j) s b) (hz : b j ∈ gaps (S.erase j) s b)
    (hh : q j ≤ mass (w j) (gaps (S.erase j) s b ∩ seg (s j) (b j)))
    (he : mass (w j) (gaps (S.erase j) s b ∩ preSeg (s j) (b j)) < q j) :
    Good w q S s b := by
  constructor
  · intro i hi l hl hli hs
    by_cases hij : i = j
    · subst i
      have hl' := Finset.mem_erase.mpr ⟨hli, hl⟩
      exact ⟨mem_gaps.mp ho l hl', mem_gaps.mp hz l hl'⟩
    have hi' := Finset.mem_erase.mpr ⟨hij, hi⟩
    by_cases hlj : l = j
    · subst l
      exact (mem_gaps.mp ho i hi' hs).elim
    exact hb.nest i hi' l (Finset.mem_erase.mpr ⟨hlj, hl⟩) hli hs
  · intro i hi
    by_cases hij : i = j
    · subst i
      rwa [outer_award ho]
    have hi' := Finset.mem_erase.mpr ⟨hij, hi⟩
    rw [award_erase ho hi']
    exact hb.hit i hi'
  · intro i hi
    by_cases hij : i = j
    · subst i
      rwa [outer_award ho, erase_end]
    have hi' := Finset.mem_erase.mpr ⟨hij, hi⟩
    rw [award_erase ho hi']
    exact hb.early i hi'

/-- Minimize the forward distance to a free cell meeting the threshold.
If the strict prefix sufficed, its last free cell would be earlier. -/
lemma first_hit {v : Fin M → ℝ} {t : ℝ} (hv : ∀ y, 0 ≤ v y)
    (V : Finset (Fin M)) (a : Fin M) (ht : 0 < t) (hL : t ≤ mass v V) :
    ∃ z ∈ V, t ≤ mass v (V ∩ seg a z) ∧ mass v (V ∩ preSeg a z) < t := by
  have last : ∀ U : Finset (Fin M), t ≤ mass v U →
      ∃ z ∈ U, U ⊆ seg a z := by
    intro U hU
    have hn : U.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he] at hU
      simp [mass, ht.not_ge] at hU
    obtain ⟨z, hz, hm⟩ := U.exists_max_image (hops a) hn
    exact ⟨z, hz, fun y hy => mem_seg.mpr (hm y hy)⟩
  obtain ⟨l, hl, hsl⟩ := last V hL
  let A := V.filter fun z => t ≤ mass v (V ∩ seg a z)
  have hl' : l ∈ A := Finset.mem_filter.mpr ⟨hl,
    hL.trans (mass_mono hv fun y hy => Finset.mem_inter.mpr ⟨hy, hsl hy⟩)⟩
  obtain ⟨z, hz, hm⟩ := A.exists_min_image (hops a) ⟨l, hl'⟩
  obtain ⟨hz, hs⟩ := Finset.mem_filter.mp hz
  refine ⟨z, hz, hs, ?_⟩
  by_contra! he
  obtain ⟨y, hy, hsy⟩ := last _ he
  obtain ⟨hyV, hyp⟩ := Finset.mem_inter.mp hy
  apply (mem_preSeg.mp hyp).not_ge
  apply hm
  refine Finset.mem_filter.mpr ⟨hyV, he.trans (mass_mono hv ?_)⟩
  exact fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hsy hx⟩

/-- Exact criterion on a fiber. The prefix at x excludes x itself. -/
theorem outer_insert {n M : ℕ} {w : Fin n → Fin M → ℝ} {q : Fin n → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hq : ∀ i, 0 < q i)
    (S : Finset (Fin n)) (s : Fin n → Fin M) (j : Fin n) (hj : j ∈ S) (x : Fin M) :
    let V := free w q (S.erase j) s
    covers w q S s j x ↔ q j ≤ mass (w j) V ∧ s j ∈ V ∧
      mass (w j) (V ∩ preSeg (s j) x) < q j := by
  intro V
  constructor
  · rintro ⟨b, hb, ho, hx⟩
    have hs := (delete_outer hj hb ho).1
    have h₁ := hb.hit j hj
    have h₂ := hb.early j hj
    rw [outer_award ho] at h₁ h₂
    rw [erase_end] at h₂
    have hV : V = gaps (S.erase j) s b := free_eq hw hs
    rw [hV]
    refine ⟨h₁.trans (mass_mono (hw j) Finset.inter_subset_left), ho, ?_⟩
    refine lt_of_le_of_lt (mass_mono (hw j) ?_) h₂
    intro y hy
    obtain ⟨hy, hp⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨hy, mem_preSeg.mpr ((mem_preSeg.mp hp).trans_le (mem_seg.mp hx))⟩
  · rintro ⟨hL, ho, hx⟩
    obtain ⟨b, hb, _⟩ := mem_free.mp ho
    obtain ⟨z, hz, hh, he⟩ := first_hit (hw j) V (s j) (hq j) hL
    let c := Function.update b j z
    have hc : Good w q (S.erase j) s c := good_on (fun _ _ => rfl)
      (fun l hl => (Function.update_of_ne (Finset.mem_erase.mp hl).1 z b).symm) hb
    have hV : V = gaps (S.erase j) s c := free_eq hw hc
    have hcz : c j = z := Function.update_self _ _ _
    rw [hV] at ho hz hh he
    refine ⟨c, add_outer hc ho (by rwa [hcz]) (by rwa [hcz]) (by rwa [hcz]), ho, ?_⟩
    rw [hcz, mem_seg]
    by_contra! hlt
    rw [hV] at hx
    refine hx.not_ge (hh.trans (mass_mono (hw j) ?_))
    intro y hy
    obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨hy, mem_preSeg.mpr ((mem_seg.mp hy').trans_lt hlt)⟩

/-- Going backwards from x, the cells counted before x are precisely
the nonzero backward distances up to and including the starting cell. -/
lemma backwards {a x y : Fin M} :
    y ∈ preSeg a x ↔ y ≠ x ∧ hops y x ≤ hops a x := by
  rw [mem_preSeg]
  unfold hops
  split_ifs <;> omega

lemma hops_inj_left {a b x : Fin M} (h : hops a x = hops b x) : a = b := by
  unfold hops at h
  split_ifs at h <;> omega

/-- The error of the weighted start grid is at most one cell, even at ties.
For the lower bound, remove the nearest rejected start from its prefix.
For the upper bound, use the farthest accepted start other than x and
allow the extra weight of x. -/
theorem grid_error {M : ℕ} (v : Fin M → ℝ) (V : Finset (Fin M)) (x : Fin M)
    (t e : ℝ) (hv : ∀ y, 0 ≤ v y) (he : ∀ y, v y ≤ e)
    (ht : 0 < t) (hL : t ≤ mass v V) :
    let A := V.filter fun a => mass v (V ∩ preSeg a x) < t
    t - e ≤ mass v A ∧ mass v A ≤ t + e := by
  intro A
  constructor
  · by_cases hall : V ⊆ A
    · exact (sub_le_self _ ((hv x).trans (he x))).trans (hL.trans (mass_mono hv hall))
    have hn : (V \ A).Nonempty := Finset.sdiff_nonempty.mpr hall
    obtain ⟨a, ha, hm⟩ := (V \ A).exists_min_image (fun z => hops z x) hn
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
    have hb : t ≤ mass v (V ∩ preSeg a x) :=
      le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨ha, h⟩)
    have hax : a ≠ x := by
      intro heq
      subst a
      simp [preSeg, hops, mass, ht.not_ge] at hb
    have ha' : a ∈ V ∩ preSeg a x :=
      Finset.mem_inter.mpr ⟨ha, backwards.mpr ⟨hax, le_rfl⟩⟩
    have hs : (V ∩ preSeg a x).erase a ⊆ A := by
      intro y hy
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyV, hp⟩ := Finset.mem_inter.mp hy
      by_contra hyA
      exact hne (hops_inj_left (le_antisymm (backwards.mp hp).2
        (hm y (Finset.mem_sdiff.mpr ⟨hyV, hyA⟩))))
    have hsum := Finset.sum_erase_add _ v ha'
    have hle := mass_mono hv hs
    unfold mass at *
    linarith [he a]
  · by_cases hn : (A.erase x).Nonempty
    · obtain ⟨a, ha, hm⟩ := (A.erase x).exists_max_image (fun z => hops z x) hn
      have ht' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
      have hs : A.erase x ⊆ V ∩ preSeg a x := by
        intro y hy
        obtain ⟨hne, hyA⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hyA).1, backwards.mpr ⟨hne, hm y hy⟩⟩
      have hle := (mass_mono hv hs).trans ht'.le
      by_cases hx : x ∈ A
      · have hsum := Finset.sum_erase_add _ v hx
        unfold mass at *
        linarith [he x]
      · rw [Finset.erase_eq_of_notMem hx] at hle
        exact hle.trans (le_add_of_nonneg_right ((hv x).trans (he x)))
    · have hs : A ⊆ {x} := by
        intro y hy
        exact Finset.mem_singleton.mpr (by
          by_contra hne
          exact hn ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩⟩)
      apply (mass_mono hv hs).trans
      simpa [mass] using (he x).trans (le_add_of_nonneg_left ht.le)

/- Product law on full tuples. Coordinates outside S are harmless. -/
def wt (w : Fin n → Fin M → ℝ) (s : Fin n → Fin M) : ℝ := ∏ i, w i (s i)

def avg (w : Fin n → Fin M → ℝ) (f : (Fin n → Fin M) → ℝ) : ℝ :=
  ∑ s, wt w s * f s

def resample (w : Fin n → Fin M → ℝ) (j : Fin n)
    (f : (Fin n → Fin M) → ℝ) (s : Fin n → Fin M) : ℝ :=
  ∑ a, w j a * f (Function.update s j a)

lemma wt_nonneg (hw : Grid w e) (s : Fin n → Fin M) : 0 ≤ wt w s :=
  Finset.prod_nonneg fun i _ => hw.nonneg i _

lemma avg_const (hw : Grid w e) (r : ℝ) : avg w (fun _ => r) = r := by
  unfold avg wt
  rw [← Finset.sum_mul, ← Fintype.prod_sum (κ := fun _ => Fin M) w]
  simp [hw.total]

lemma avg_mono (hw : Grid w e) {f g : (Fin n → Fin M) → ℝ} (h : ∀ s, f s ≤ g s) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (wt_nonneg hw s)

lemma avg_sub (w : Fin n → Fin M → ℝ) (f g : (Fin n → Fin M) → ℝ) :
    avg w (fun s => f s - g s) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

/-- Swapping a fresh draw for coordinate j with its old value preserves
the product law. Thus each summand may condition on different coordinates. -/
lemma avg_resample (hw : Grid w e) (j : Fin n) (f : (Fin n → Fin M) → ℝ) :
    avg w (resample w j f) = avg w f := by
  let swap := fun p : (Fin n → Fin M) × Fin M => (Function.update p.1 j p.2, p.1 j)
  have hinv : Function.Involutive swap := by
    rintro ⟨s, a⟩
    simp [swap, Function.update_idem]
  let u := fun p : (Fin n → Fin M) × Fin M => wt w p.1 * (w j p.2 * f (Function.update p.1 j p.2))
  let v := fun p : (Fin n → Fin M) × Fin M => wt w p.1 * (w j p.2 * f p.1)
  have he : ∑ p, u p = ∑ p, v p := by
    apply Fintype.sum_equiv (hinv.toPerm) u v
    rintro ⟨s, a⟩
    change wt w s * (w j a * f (Function.update s j a)) =
      wt w (Function.update s j a) * (w j (s j) * f (Function.update s j a))
    unfold wt
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => w i (Function.update s j a i))
          (Finset.mem_univ j), Function.update_self]
    have hprod : (∏ i ∈ Finset.univ.erase j, w i (Function.update s j a i)) =
        ∏ i ∈ Finset.univ.erase j, w i (s i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hprod]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [u, v, ← Finset.mul_sum, ← Finset.sum_mul, hw.total, one_mul, avg, resample] using he

lemma avg_mass (w : Fin n → Fin M → ℝ) (v : Fin M → ℝ)
    (U : (Fin n → Fin M) → Finset (Fin M)) :
    avg w (fun s => mass v (U s)) =
      ∑ y, v y * avg w (fun s => flag (y ∈ U s)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : mass v (U s) = ∑ y, if y ∈ U s then v y else 0 := by
    rw [← Finset.sum_filter]
    simp [mass]
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ U s <;> simp [flag, h, mul_comm]

lemma avg_mass_lb (hw : Grid w e) (i : Fin n)
    (U : (Fin n → Fin M) → Finset (Fin M)) (r : ℝ)
    (h : ∀ y, r ≤ avg w (fun s => flag (y ∈ U s))) :
    r ≤ avg w (fun s => mass (w i) (U s)) := by
  rw [avg_mass]
  calc
    r = ∑ y, w i y * r := by rw [← Finset.sum_mul, hw.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hw.nonneg i y)

/-- When the test start moves with j it detects every outer insertion.
When fixed it is just another test cell for the grid estimate. -/
lemma fiber_bound (hw : Grid w e) (hq : ∀ i, 0 < q i)
    (S : Finset (Fin n)) (s : Fin n → Fin M) (i j : Fin n) (hj : j ∈ S) (x : Fin M) :
    (if j = i then mass (w i) (free w q (S.erase i) s) - q i else 0) - 2 * e ≤
      resample w j (fun u => flag (covers w q S u j (u i)) - flag (covers w q S u j x)) s := by
  let V := free w q (S.erase j) s
  have he : 0 ≤ e := (hw.nonneg j x).trans (hw.small j x)
  have crit (a y : Fin M) :
      covers w q S (Function.update s j a) j y ↔ q j ≤ mass (w j) V ∧ a ∈ V ∧
        mass (w j) (V ∩ preSeg a y) < q j := by
    have hV : free w q (S.erase j) (Function.update s j a) = V :=
      free_on fun l hl => Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
    have hc := outer_insert hw.nonneg hq S (Function.update s j a) j hj y
    dsimp only at hc
    rw [hc, hV, Function.update_self]
  by_cases hL : q j ≤ mass (w j) V
  · have test (y : Fin M) :
        q j - e ≤ (∑ a, w j a * flag (covers w q S (Function.update s j a) j y)) ∧
        (∑ a, w j a * flag (covers w q S (Function.update s j a) j y)) ≤ q j + e := by
      have eq : (∑ a, w j a * flag (covers w q S (Function.update s j a) j y)) =
          mass (w j) (V.filter fun a => mass (w j) (V ∩ preSeg a y) < q j) := by
        let A := V.filter fun a => mass (w j) (V ∩ preSeg a y) < q j
        have hr : mass (w j) A = ∑ a, if a ∈ A then w j a else 0 := by
          rw [← Finset.sum_filter]
          simp [mass]
        rw [hr]
        simp only [crit, hL, true_and, A, Finset.mem_filter, flag, mul_ite, mul_one, mul_zero]
      rw [eq]
      exact grid_error _ _ _ _ _ (hw.nonneg j) (hw.small j) (hq j) hL
    unfold resample
    simp only [mul_sub, Finset.sum_sub_distrib]
    by_cases hji : j = i
    · subst i
      rw [if_pos rfl]
      have eq : (∑ a, w j a * flag (covers w q S (Function.update s j a) j
          (Function.update s j a j))) = mass (w j) V := by
        have h0 : ∀ a : Fin M, preSeg a a = ∅ := by intro a; simp [preSeg, hops]
        simp only [Function.update_self, crit, hL, true_and, h0, Finset.inter_empty]
        simp only [mass, Finset.sum_empty, hq j, and_true, flag, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp
      rw [eq]
      change mass (w j) V - q j - 2 * e ≤ _
      linarith [(test x).2]
    · simp only [if_neg hji, Function.update_of_ne (Ne.symm hji)]
      linarith [(test x).2, (test (s i)).1]
  · have hn (a y : Fin M) : ¬ covers w q S (Function.update s j a) j y :=
      fun h => hL ((crit a y).mp h).1
    simp only [resample, flag, if_neg (hn _ _), sub_zero, mul_zero, Finset.sum_const_zero]
    split
    · next h =>
        subst i
        change mass (w j) V - q j - 2 * e ≤ 0
        linarith
    · linarith

/-- Sum the resampled bounds. Only the diagonal term uses the free
mass for the smaller tuple. -/
lemma avg_step (hw : Grid w e) (hq : ∀ i, 0 < q i) (hi : i ∈ S) (x : Fin M) :
    avg w (fun s => mass (w i) (free w q (S.erase i) s)) - q i - S.card * (2 * e) ≤
      avg w (fun s => flag (x ∈ free w q S s)) := by
  let f := fun j (s : Fin n → Fin M) =>
    flag (covers w q S s j (s i)) - flag (covers w q S s j x)
  have exch (g : Fin n → (Fin n → Fin M) → ℝ) :
      avg w (fun s => ∑ j ∈ S, g j s) = ∑ j ∈ S, avg w (g j) := by
    simp only [avg, Finset.mul_sum]
    rw [Finset.sum_comm]
  have eq : avg w (fun s => flag (x ∈ free w q S s)) =
      avg w (fun s => ∑ j ∈ S, resample w j (f j) s) := by
    have ha : (fun s => flag (x ∈ free w q S s)) = fun s => ∑ j ∈ S, f j s :=
      funext fun s => arc_balance hw.nonneg S s i hi x
    rw [ha, exch f, exch (fun j => resample w j (f j))]
    exact Finset.sum_congr rfl fun j _ => (avg_resample hw j (f j)).symm
  let g := fun s => mass (w i) (free w q (S.erase i) s)
  calc
    _ = avg w (fun s => g s - q i - S.card * (2 * e)) := by
      rw [avg_sub w (fun s => g s - q i) (fun _ => S.card * (2 * e)),
        avg_sub w g (fun _ => q i), avg_const hw, avg_const hw]
    _ ≤ _ := by
      rw [eq]
      apply avg_mono hw
      intro s
      have h := Finset.sum_le_sum (s := S) fun j hj => fiber_bound hw hq S s i j hj x
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hi, Finset.sum_const,
        nsmul_eq_mul] at h
      exact h

def loss (S : Finset (Fin n)) (e : ℝ) : ℝ := (S.card : ℝ) * (S.card + 1 : ℝ) * e

/-- The bound for every cell lets us average against the next agent's
own weights. With k active agents the new error term is 2ke. -/
lemma avg_point (hw : Grid w e) (hq : ∀ i, 0 < q i) (S : Finset (Fin n)) :
    ∀ x : Fin M, 1 - (∑ j ∈ S, q j) - loss S e ≤ avg w (fun s => flag (x ∈ free w q S s)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have hx (s : Fin n → Fin M) : x ∈ free w q ∅ s :=
      mem_free.mpr ⟨s, by constructor <;> simp, by simp [mem_gaps]⟩
    simp only [flag, if_pos (hx _), avg_const hw, loss, Finset.card_empty, Nat.cast_zero,
      zero_mul, Finset.sum_empty, sub_zero, le_refl]
  | @insert i T hi ih =>
    intro x
    have h := avg_step hw hq (Finset.mem_insert_self i T) x
    rw [Finset.erase_insert hi] at h
    refine le_trans ?_ h
    have ht := avg_mass_lb hw i (free w q T) _ ih
    rw [Finset.sum_insert hi, loss, Finset.card_insert_of_notMem hi]
    unfold loss at ht
    push_cast
    linarith

/-- Averaging, including the choice of a successful tuple for the reserve d. -/
theorem average {n M : ℕ} {w : Fin n → Fin M → ℝ} {q : Fin n → ℝ} {e : ℝ}
    (hw : Grid w e) (hq : ∀ i, 0 < q i) (S : Finset (Fin n)) (d : Fin n)
    (hp : 0 < 1 - (∑ j ∈ S, q j) - loss S e) :
    ∃ s b, Good w q S s b ∧
      1 - (∑ j ∈ S, q j) - loss S e ≤ mass (w d) (gaps S s b) := by
  let r := 1 - (∑ j ∈ S, q j) - loss S e
  let g := fun s => mass (w d) (free w q S s)
  have hav : r ≤ avg w g := avg_mass_lb hw d _ _ (avg_point hw hq S)
  have hn : Nonempty (Fin M) := by
    by_contra h
    have : IsEmpty (Fin M) := not_nonempty_iff.mp h
    simpa using hw.total d
  obtain ⟨s, _, hmax⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
  have hs : r ≤ g s := hav.trans ((avg_mono hw (g := fun _ => g s)
    (fun u => hmax u (Finset.mem_univ _))).trans_eq (avg_const hw _))
  have hne : (free w q S s).Nonempty := by
    by_contra h
    have hpos : 0 < g s := hp.trans_le hs
    simp [g, Finset.not_nonempty_iff_eq_empty.mp h, mass] at hpos
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hb, _⟩ := mem_free.mp hx
  exact ⟨s, b, hb, by rw [← free_eq hw.nonneg hb]; exact hs⟩

/- Analytic interfaces. Half-open intervals are disjoint even with repeats. -/
def cum (μ : Measure ℝ) (r : ℝ) : ℝ := ∫ _ in (0 : ℝ)..r, (1 : ℝ) ∂μ

lemma cum_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cum μ) :=
  intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0

lemma cum_diff (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (h : a ≤ b) :
    μ.real (Set.Ioc a b) = cum μ b - cum μ a := by
  unfold cum
  rw [intervalIntegral.integral_interval_sub_left intervalIntegrable_const
    intervalIntegrable_const, intervalIntegral.integral_of_le h, setIntegral_const]
  simp

def cells (μ : Fin n → Measure ℝ) (M : ℕ) (t : ℕ → ℝ) (i : Fin n) (x : Fin M) : ℝ :=
  (μ i).real (Set.Ioc (t x.val) (t (x.val + 1)))

variable {K : ℕ}

def pieces (c : Fin (K + 2) → ℝ) (o : Fin (K + 1) → Fin n) (i : Fin n) : Set ℝ :=
  ⋃ j ∈ {j : Fin (K + 1) | o j = i}, Set.Ioc (c j.castSucc) (c j.succ)

def Approx (μ : Fin n → Measure ℝ) (q : Fin n → ℝ) (K : ℕ) (r : ℝ) : Prop :=
  ∃ (c : Fin (K + 2) → ℝ) (o : Fin (K + 1) → Fin n),
    Monotone c ∧ c 0 = 0 ∧ c (Fin.last (K + 1)) = 1 ∧
      ∀ i, q i - r ≤ (μ i).real (pieces c o i)

/-- A single uniform subdivision works for all agents. -/
theorem fine_mesh {n : ℕ} (μ : Fin n → Measure ℝ)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (ha : ∀ i, NullSingletonClass (μ i))
    (h1 : ∀ i, μ i (Set.Icc 0 1) = 1) (e : ℝ) (he : 0 < e) :
    ∃ (M : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = 0 ∧ t M = 1 ∧ Grid (cells μ M t) e := by
  have hd : ∀ᶠ M : ℕ in atTop, ∀ i : Fin n,
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, dist a b ≤ 1 / (M : ℝ) →
        dist (cum (μ i) a) (cum (μ i) b) < e := by
    apply eventually_all.mpr
    intro i
    have h := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0 : ℝ) 1) (cum_cont (μ i)).continuousOn
    obtain ⟨δ, hδ, hh⟩ := Metric.uniformContinuousOn_iff.mp h e he
    filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ] with M hM
    exact fun a ha b hb hab => hh a ha b hb (hab.trans_lt hM)
  obtain ⟨M, hM, hb⟩ := ((eventually_gt_atTop 0).and hd).exists
  let t : ℕ → ℝ := fun k => k / (M : ℝ)
  have hpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hmono : Monotone t := fun _ _ h => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h) hpos.le
  have ht : t 0 = 0 := by simp [t]
  have ht' : t M = 1 := div_self hpos.ne'
  have hmem (k : ℕ) (hk : k ≤ M) : t k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht ▸ hmono (Nat.zero_le k), ht' ▸ hmono hk⟩
  refine ⟨M, t, hmono, ht, ht', fun i x => measureReal_nonneg, ?_, ?_⟩
  · intro i x
    have step : dist (t (x.val + 1)) (t x.val) ≤ 1 / (M : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ _)))]
      simp [t, add_div]
    have h := hb i _ (hmem _ x.isLt) _ (hmem _ x.isLt.le) step
    rw [Real.dist_eq] at h
    rw [cells, cum_diff _ (hmono (Nat.le_succ _))]
    exact (le_abs_self _).trans h.le
  · intro i
    let f : ℕ → ℝ := fun l => cum (μ i) (t l)
    calc
      _ = ∑ x : Fin M, (f (x.val + 1) - f x.val) := by
        apply Finset.sum_congr rfl
        intro x _
        exact cum_diff _ (hmono (Nat.le_succ _))
      _ = f M - f 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun l => f (l + 1) - f l), Finset.sum_range_sub]
      _ = 1 := by
        dsimp [f]
        rw [ht, ht', ← cum_diff _ zero_le_one, measureReal_congr Ioc_ae_eq_Icc,
          measureReal_def, h1 i, ENNReal.toReal_one]

/- Open the circle at cell zero. A segment can change only at its
first cell or immediately after its last cell. -/
def allot (d : Fin n) (s b : Fin n → Fin M) (i : Fin n) : Finset (Fin M) :=
  let T := Finset.univ.erase d
  if i = d then gaps T s b else award T s b i

lemma active {d i : Fin n} (h : i ≠ d) : i ∈ Finset.univ.erase d :=
  Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩

lemma allot_unique {d : Fin n} {x : Fin M}
    (hi : x ∈ allot d s b i) (hj : x ∈ allot d s b j) : i = j := by
  by_contra hij
  by_cases hid : i = d
  · subst i
    simp only [allot, if_neg (Ne.symm hij)] at hi hj
    exact mem_gaps.mp hi j (active (Ne.symm hij)) (Finset.mem_filter.mp hj).1
  by_cases hjd : j = d
  · subst j
    simp only [allot, if_neg hid] at hi hj
    exact mem_gaps.mp hj i (active hid) (Finset.mem_filter.mp hi).1
  simp only [allot, if_neg hid, if_neg hjd] at hi hj
  obtain ⟨hxi, hai⟩ := Finset.mem_filter.mp hi
  obtain ⟨hxj, haj⟩ := Finset.mem_filter.mp hj
  have hsi : s i ∉ seg (s j) (b j) := fun hs => haj i (active hid) hij hs hxi
  exact hai j (active hjd) (Ne.symm hij) (crosses hxi hxj hsi) hxj

lemma allot_const {d : Fin n} {x y : Fin M}
    (h : ∀ l ∈ Finset.univ.erase d, x ∈ seg (s l) (b l) ↔ y ∈ seg (s l) (b l))
    (hx : x ∈ allot d s b i) : y ∈ allot d s b i := by
  by_cases hid : i = d
  · simp only [allot, if_pos hid, mem_gaps] at hx ⊢
    exact fun j hj hy => hx j hj ((h j hj).mpr hy)
  simp only [allot, if_neg hid] at hx ⊢
  obtain ⟨hx, ha⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨(h i (active hid)).mp hx,
    fun l hl hli hs hy => ha l hl hli hs ((h l hl).mpr hy)⟩

def marks (d : Fin n) (s b : Fin n → Fin M) : Finset ℕ :=
  let T := Finset.univ.erase d
  insert 0 (insert M ((T.image fun i => (s i).val) ∪ (T.image fun i => (b i).val + 1)))

lemma marks_bound (d : Fin n) (s b : Fin n → Fin M) :
    (marks d s b).card ≤ 2 * n - 2 + 2 := by
  let T := Finset.univ.erase d
  let A := T.image fun i => (s i).val
  let B := T.image fun i => (b i).val + 1
  have hA : A.card ≤ T.card := Finset.card_image_le
  have hB : B.card ≤ T.card := Finset.card_image_le
  have hT : T.card = n - 1 := by simp [T]
  have h₁ := Finset.card_union_le A B
  have h₂ := Finset.card_insert_le M (A ∪ B)
  have h₃ := Finset.card_insert_le 0 (insert M (A ∪ B))
  change (insert 0 (insert M (A ∪ B))).card ≤ _
  omega

/-- List all distinct marks in order and repeat the last to fill the slots. -/
lemma padded_cuts {B : Finset ℕ} (hcard : B.card ≤ K + 2) (h0 : 0 ∈ B)
    (hM : M ∈ B) (hmax : ∀ l ∈ B, l ≤ M) :
    ∃ f : Fin (K + 2) → ℕ, Monotone f ∧ f 0 = 0 ∧ f (Fin.last (K + 1)) = M ∧
      ∀ l ∈ B, ∃ k, f k = l := by
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨0, h0⟩
  let idx : Fin (K + 2) → Fin B.card := fun i => ⟨min i.val (B.card - 1), by omega⟩
  let f := fun i => B.orderEmbOfFin rfl (idx i)
  have hm : Monotone f := by
    intro i j hij
    apply (B.orderEmbOfFin rfl).monotone
    exact Fin.le_def.mpr (min_le_min_right _ (Fin.le_def.mp hij))
  have hs : ∀ l ∈ B, ∃ k, f k = l := by
    intro l hl
    have hr : l ∈ Set.range (B.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := hr
    let k : Fin (K + 2) := ⟨i.val, by omega⟩
    have hk : idx k = i := Fin.ext (min_eq_left (by change i.val ≤ B.card - 1; omega))
    exact ⟨k, by simp only [f, hk]⟩
  obtain ⟨l, hl⟩ := hs 0 h0
  obtain ⟨r, hr⟩ := hs M hM
  exact ⟨f, hm, Nat.eq_zero_of_le_zero ((hm (Fin.zero_le l)).trans_eq hl),
    le_antisymm (hmax _ (B.orderEmbOfFin_mem rfl _))
      (hr ▸ hm (Fin.le_last r)), hs⟩

lemma block_exists {f : Fin (K + 2) → ℕ} (h0 : f 0 = 0)
    (hM : f (Fin.last (K + 1)) = M) (x : Fin M) :
    ∃ j : Fin (K + 1), f j.castSucc ≤ x.val ∧ x.val < f j.succ := by
  let C := Finset.univ.filter fun k => f k ≤ x.val
  have hn : C.Nonempty := ⟨0, by simp [C, h0]⟩
  obtain ⟨k, hk, hm⟩ := C.exists_max_image Fin.val hn
  have hle := (Finset.mem_filter.mp hk).2
  have hne : k ≠ Fin.last (K + 1) := by
    intro he
    rw [he, hM] at hle
    omega
  have hlt : k.val < K + 1 := by
    have hbound := Fin.le_last k
    exact lt_of_le_of_ne (Fin.le_def.mp hbound) (fun h => hne (Fin.ext h))
  let j : Fin (K + 1) := ⟨k.val, hlt⟩
  have he : j.castSucc = k := rfl
  refine ⟨j, he.symm ▸ hle, ?_⟩
  by_contra! hj
  have h := hm j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  change k.val + 1 ≤ k.val at h
  omega

lemma mark_side {f : Fin (K + 2) → ℕ} (hf : Monotone f)
    {a : Fin (K + 1)} {x y z : ℕ} (hx : f a.castSucc ≤ x ∧ x < f a.succ)
    (hy : f a.castSucc ≤ y ∧ y < f a.succ) (hz : ∃ k, f k = z) : z ≤ x ↔ z ≤ y := by
  obtain ⟨k, rfl⟩ := hz
  by_cases h : k ≤ a.castSucc
  · exact iff_of_true ((hf h).trans hx.1) ((hf h).trans hy.1)
  · have hl : a.succ ≤ k := Fin.le_def.mpr (Fin.lt_def.mp (lt_of_not_ge h))
    exact iff_of_false (hx.2.trans_le (hf hl)).not_ge (hy.2.trans_le (hf hl)).not_ge

lemma block_const {d : Fin n} {f : Fin (K + 2) → ℕ} (hf : Monotone f)
    (hs : ∀ z ∈ marks d s b, ∃ k, f k = z) {a : Fin (K + 1)} {x y : Fin M}
    (hx : f a.castSucc ≤ x.val ∧ x.val < f a.succ)
    (hy : f a.castSucc ≤ y.val ∧ y.val < f a.succ)
    (hi : x ∈ allot d s b i) : y ∈ allot d s b i := by
  refine allot_const ?_ hi
  intro l hl
  have hm : (s l).val ∈ marks d s b := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)))
  have he : (b l).val + 1 ∈ marks d s b := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)))
  have h₁ := mark_side hf hx hy (hs _ hm)
  have h₂ := mark_side hf hx hy (hs _ he)
  simp only [mem_seg, hops]
  split_ifs <;> omega

/-- Each block may be assigned to any claimant in it. Constancy forces
all such claims to agree. Blocks without claims go to d. -/
lemma line_owners (d : Fin n) (s b : Fin n → Fin M) (K : ℕ)
    (hf : (marks d s b).card ≤ K + 2) :
    ∃ (f : Fin (K + 2) → ℕ) (o : Fin (K + 1) → Fin n),
      Monotone f ∧ f 0 = 0 ∧ f (Fin.last (K + 1)) = M ∧
        ∀ i, ∀ x ∈ allot d s b i, ∃ j, o j = i ∧ f j.castSucc ≤ x.val ∧ x.val < f j.succ := by
  have hmax : ∀ l ∈ marks d s b, l ≤ M := by
    intro l hl
    simp only [marks, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with rfl | rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> omega
  obtain ⟨f, hm, h0, hM, hs⟩ := padded_cuts hf (by simp [marks]) (by simp [marks]) hmax
  have ho (j : Fin (K + 1)) : ∃ i : Fin n, ∀ x : Fin M,
      (f j.castSucc ≤ x.val ∧ x.val < f j.succ) → ∀ l, x ∈ allot d s b l → i = l := by
    by_cases h : ∃ x : Fin M, (f j.castSucc ≤ x.val ∧ x.val < f j.succ) ∧
        ∃ l, x ∈ allot d s b l
    · obtain ⟨x, hx, l, hl⟩ := h
      exact ⟨l, fun y hy i hi => allot_unique (block_const hm hs hx hy hl) hi⟩
    · exact ⟨d, fun x hx i hi => (h ⟨x, hx, i, hi⟩).elim⟩
  choose o ho using ho
  refine ⟨f, o, hm, h0, hM, ?_⟩
  intro i x hx
  obtain ⟨j, hj⟩ := block_exists h0 hM x
  exact ⟨j, ho j x hj i hx, hj⟩

/-- Realize cell awards by at most two marks per non-reserved agent. -/
theorem cut_count {n M : ℕ} (μ : Fin n → Measure ℝ)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : t 0 = 0) (hM : t M = 1)
    (d : Fin n) (s b : Fin n → Fin M) :
    ∃ (c : Fin (2 * n - 2 + 2) → ℝ) (o : Fin (2 * n - 2 + 1) → Fin n),
      Monotone c ∧ c 0 = 0 ∧ c (Fin.last (2 * n - 2 + 1)) = 1 ∧
        ∀ i, mass (cells μ M t i) (allot d s b i) ≤ (μ i).real (pieces c o i) := by
  obtain ⟨f, o, hf, hf0, hfM, ho⟩ := line_owners d s b _ (marks_bound d s b)
  refine ⟨t ∘ f, o, ht.comp hf, by simp [hf0, h0], by simp [hfM, hM], ?_⟩
  intro i
  let A := allot d s b i
  let J := fun x : Fin M => Set.Ioc (t x.val) (t (x.val + 1))
  have hd : (A : Set (Fin M)).PairwiseDisjoint J := by
    intro x _ y _ hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (ht (show x.val + 1 ≤ y.val from h))
    · exact (Set.Ioc_disjoint_Ioc_of_le (ht (show y.val + 1 ≤ x.val from h))).symm
  have hsub : (⋃ x ∈ A, J x) ⊆ pieces (t ∘ f) o i := by
    refine Set.iUnion₂_subset ?_
    intro x hx
    obtain ⟨j, hj, hx₁, hx₂⟩ := ho i x hx
    exact Set.subset_iUnion₂_of_subset j (show j ∈ {j | o j = i} from hj)
      (Set.Ioc_subset_Ioc (ht hx₁) (ht hx₂))
  have hv := measureReal_mono (μ := μ i) hsub (measure_ne_top (μ i) _)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)] at hv
  exact hv

lemma piece_value (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : Fin (K + 2) → ℝ}
    (hc : Monotone c) (o : Fin (K + 1) → Fin n) (i : Fin n) :
    μ.real (pieces c o i) =
      ∑ j ∈ Finset.univ.filter (fun j => o j = i),
        (cum μ (c j.succ) - cum μ (c j.castSucc)) := by
  let A := Finset.univ.filter fun j => o j = i
  let f := fun j : Fin (K + 1) => Set.Ioc (c j.castSucc) (c j.succ)
  have hu : pieces c o i = ⋃ j ∈ A, f j := by
    ext x
    simp [pieces, A, f]
  have hd : (A : Set (Fin (K + 1))).PairwiseDisjoint f := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with hab | hab
    · exact Set.Ioc_disjoint_Ioc_of_le (hc (Fin.succ_le_castSucc_iff.mpr hab))
    · exact (Set.Ioc_disjoint_Ioc_of_le (hc (Fin.succ_le_castSucc_iff.mpr hab))).symm
  rw [hu, measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
  exact Finset.sum_congr rfl fun j _ => cum_diff μ (hc j.castSucc_le_succ)

def shares (p : Fin n → ℕ) (i : Fin n) : ℝ := (p i : ℝ) / ∑ j, (p j : ℝ)

/-- Approximate half-open divisions imply the exact closed-interval goal.
Take a subsequence in the product of the coordinate cube with the finite
discrete space of owner lists. The latter component is eventually constant. -/
theorem exact_limit {n K : ℕ} (μ : Fin n → Measure ℝ) (p : Fin n → ℕ)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (ha : ∀ i, NullSingletonClass (μ i))
    (h : ∀ r : ℝ, 0 < r → Approx μ (shares p) K r) :
    WeightedDivisionWithCuts μ p K := by
  let r := fun l : ℕ => 1 / ((l : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx (l : ℕ) := h (r l) (by unfold r; positivity)
  unfold Approx at hx
  choose c o hm h0 h1 hq using hx
  let cube := Set.Icc (0 : Fin (K + 2) → ℝ) (fun _ => 1)
  have hc : IsCompact cube := isCompact_Icc
  have ho : IsCompact (Set.univ : Set (Fin (K + 1) → Fin n)) := Set.finite_univ.isCompact
  have hsub (l : ℕ) : (c l, o l) ∈ cube ×ˢ Set.univ := by
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · intro j
      change 0 ≤ c l j
      rw [← h0 l]
      exact hm l (Fin.zero_le _)
    · intro j
      change c l j ≤ 1
      rw [← h1 l]
      exact hm l (Fin.le_last _)
  obtain ⟨⟨z, a⟩, _, φ, hφ, hz⟩ := (hc.prod ho).tendsto_subseq hsub
  have ht (j : Fin (K + 2)) : Tendsto (fun l => c (φ l) j) atTop (𝓝 (z j)) :=
    hz.fst_nhds.apply_nhds j
  have hov : Tendsto (fun l => o (φ l)) atTop (𝓝 a) := hz.snd_nhds
  rw [nhds_discrete, tendsto_pure] at hov
  have hzm : Monotone z := fun i j hij =>
    le_of_tendsto_of_tendsto' (ht i) (ht j) fun l => hm (φ l) hij
  refine ⟨z, a, hzm, tendsto_nhds_unique (ht 0)
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall fun l => h0 (φ l))),
    tendsto_nhds_unique (ht _) (tendsto_nhds_of_eventually_eq
      (Eventually.of_forall fun l => h1 (φ l))), ?_⟩
  intro i
  have ht' (j : Fin (K + 2)) :
      Tendsto (fun l => cum (μ i) (c (φ l) j)) atTop (𝓝 (cum (μ i) (z j))) :=
    ((cum_cont (μ i)).tendsto _).comp (ht j)
  have hval : Tendsto (fun l => (μ i).real (pieces (c (φ l)) a i)) atTop
      (𝓝 ((μ i).real (pieces z a i))) := by
    simp only [piece_value _ (hm _), piece_value _ hzm]
    exact tendsto_finsetSum _ fun j _ => (ht' j.succ).sub (ht' j.castSucc)
  have hval' : shares p i - 0 ≤ (μ i).real (pieces z a i) := by
    refine le_of_tendsto_of_tendsto ((hr.comp hφ.tendsto_atTop).const_sub (shares p i)) hval ?_
    filter_upwards [hov] with l hl
    rw [← hl]
    exact hq (φ l) i
  rw [sub_zero] at hval'
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  exact hval'.trans (measureReal_mono (Set.iUnion₂_mono fun _ _ => Set.Ioc_subset_Icc_self) (measure_ne_top (μ i) _))

theorem main_proof : type_of% @OMA.S_mo_242112.main := by
  intro n hn μ hprob hatom hone p hp
  let d : Fin n := ⟨0, by omega⟩
  let T := Finset.univ.erase d
  have hp' (i : Fin n) : 0 < (p i : ℝ) := by exact_mod_cast hp i
  have hsum : 0 < ∑ j, (p j : ℝ) := (hp' d).trans_le
    (Finset.single_le_sum (f := fun j => (p j : ℝ)) (fun i _ => (hp' i).le) (Finset.mem_univ d))
  have hq (i : Fin n) : 0 < shares p i := div_pos (hp' i) hsum
  have htot : ∑ j, shares p j = 1 := by
    unfold shares
    rw [← Finset.sum_div, div_self hsum.ne']
  have hd : 1 - (∑ j ∈ T, shares p j) = shares p d := by
    have h := Finset.sum_erase_add Finset.univ (shares p) (Finset.mem_univ d)
    rw [htot] at h
    exact sub_eq_of_eq_add (by rw [add_comm]; exact h.symm)
  apply exact_limit μ p hprob hatom
  intro r hr
  let C := (T.card : ℝ) * (T.card + 1 : ℝ)
  let e := min r (shares p d) / (C + 1)
  have hC : 0 < C + 1 := by unfold C; positivity
  have he : 0 < e := div_pos (lt_min hr (hq d)) hC
  have hsmall : loss T e < min r (shares p d) := by
    calc
      _ = C * e := rfl
      _ < (C + 1) * e := mul_lt_mul_of_pos_right (lt_add_one C) he
      _ = _ := mul_div_cancel₀ _ hC.ne'
  obtain ⟨M, t, ht, h0, hM, hw⟩ := fine_mesh μ hprob hatom hone e he
  obtain ⟨s, b, hb, hg⟩ := average hw hq T d (by
    rw [hd]
    exact sub_pos.mpr (hsmall.trans_le (min_le_right _ _)))
  obtain ⟨c, o, hc, hc0, hc1, ho⟩ := cut_count μ hprob t ht h0 hM d s b
  refine ⟨c, o, hc, hc0, hc1, fun i => le_trans ?_ (ho i)⟩
  by_cases hi : i = d
  · subst i
    rw [hd] at hg
    simpa [allot, T] using (sub_le_sub_left (hsmall.le.trans (min_le_left _ _)) (shares p d)).trans hg
  · simpa [allot, hi, T] using (sub_le_self (shares p i) hr.le).trans (hb.hit i (active hi))

end

end OMA.S_mo_242112
theorem OMA.solution : type_of% @OMA.S_mo_242112.main := OMA.S_mo_242112.main_proof
