import OMAStatements.S_mo_406482
import Mathlib

namespace OMA.MO406482

open GromovHausdorff Metric Set

abbrev SA : Set ℝ := {0, 2}
abbrev SB : Set ℝ := {-1, 0, 1}
abbrev SC : Set ℝ := {-1, 0, 2}

lemma gh_le (S T : Set ℝ) [CompactSpace S] [Nonempty S] [CompactSpace T] [Nonempty T] (t : ℝ)
    (h1 : ∀ x ∈ S, ∃ y ∈ T, |x + t - y| ≤ 1 / 2) (h2 : ∀ y ∈ T, ∃ x ∈ S, |x + t - y| ≤ 1 / 2) :
    dist (toGHSpace S) (toGHSpace T) ≤ 1 / 2 := by
  have hΦ : Isometry (fun x : S => (x : ℝ) + t) :=
    Isometry.of_dist_eq (fun x y => by simp [Subtype.dist_eq, Real.dist_eq])
  have hΨ : Isometry (Subtype.val : T → ℝ) := isometry_subtype_coe
  show ghDist S T ≤ 1 / 2
  refine le_trans (ghDist_le_hausdorffDist hΦ hΨ) ?_
  apply hausdorffDist_le_of_mem_dist (by norm_num)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, h⟩ := h1 x x.2
    exact ⟨y, ⟨⟨y, hy⟩, rfl⟩, by rw [Real.dist_eq]; exact h⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, h⟩ := h2 y y.2
    exact ⟨x + t, ⟨⟨x, hx⟩, rfl⟩, by rw [Real.dist_eq, abs_sub_comm]; exact h⟩

lemma ghAB : dist (toGHSpace SA) (toGHSpace SB) ≤ 1 / 2 := by
  apply gh_le SA SB (-1 / 2)
  · intro x hx
    have hx' : x = 0 ∨ x = 2 := by simpa [SA] using hx
    rcases hx' with rfl | rfl
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨1, by simp, by rw [abs_le]; constructor <;> norm_num⟩
  · intro y hy
    have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by simpa [SB] using hy
    rcases hy' with rfl | rfl | rfl
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨2, by simp, by rw [abs_le]; constructor <;> norm_num⟩

lemma ghAC : dist (toGHSpace SA) (toGHSpace SC) ≤ 1 / 2 := by
  apply gh_le SA SC (-1 / 2)
  · intro x hx
    have hx' : x = 0 ∨ x = 2 := by simpa [SA] using hx
    rcases hx' with rfl | rfl
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨2, by simp, by rw [abs_le]; constructor <;> norm_num⟩
  · intro y hy
    have hy' : y = -1 ∨ y = 0 ∨ y = 2 := by simpa [SC] using hy
    rcases hy' with rfl | rfl | rfl
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨2, by simp, by rw [abs_le]; constructor <;> norm_num⟩

lemma ghBC : dist (toGHSpace SB) (toGHSpace SC) ≤ 1 / 2 := by
  apply gh_le SB SC (1 / 2)
  · intro x hx
    have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by simpa [SB] using hx
    rcases hx' with rfl | rfl | rfl
    · exact ⟨-1, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨2, by simp, by rw [abs_le]; constructor <;> norm_num⟩
  · intro y hy
    have hy' : y = -1 ∨ y = 0 ∨ y = 2 := by simpa [SC] using hy
    rcases hy' with rfl | rfl | rfl
    · exact ⟨-1, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨0, by simp, by rw [abs_le]; constructor <;> norm_num⟩
    · exact ⟨1, by simp, by rw [abs_le]; constructor <;> norm_num⟩

lemma near {Z : Type} [MetricSpace Z] {S T : Type} [MetricSpace S] [CompactSpace S] [Nonempty S]
    [MetricSpace T] [CompactSpace T] [Nonempty T] (g : S → Z) (h : T → Z)
    (hg : Isometry g) (hh : Isometry h)
    (H : hausdorffDist (range g) (range h) ≤ 1 / 2) (x : S) :
    ∃ y : T, dist (g x) (h y) < 5 / 8 := by
  have fin : hausdorffEDist (range g) (range h) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty g) (range_nonempty h)
      (isCompact_range hg.continuous).isBounded (isCompact_range hh.continuous).isBounded
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt (r := 5 / 8) (mem_range_self x)
    (lt_of_le_of_lt H (by norm_num)) fin
  exact ⟨y, hy⟩

lemma transport (p : GHSpace) (S : Set ℝ) [CompactSpace S] [Nonempty S] (hp : p = toGHSpace S)
    {Z : Type} [MetricSpace Z] (f : p.Rep → Z) (hf : Isometry f) :
    ∃ g : S → Z, Isometry g ∧ range g = range f := by
  subst hp
  obtain ⟨e⟩ : Nonempty ((toGHSpace S).Rep ≃ᵢ S) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (GHSpace.toGHSpace_rep _)
  exact ⟨f ∘ e.symm, hf.comp e.symm.isometry, e.symm.surjective.range_comp f⟩

lemma core {Z : Type} [MetricSpace Z] (p q bm b0 bp c1 c2 : Z)
    (hpq : dist p q = 2) (hb1 : dist bm b0 = 1) (hb2 : dist b0 bp = 1) (hc : dist c1 c2 = 3)
    (h1 : dist c1 p < 5 / 8) (h2 : dist c2 q < 5 / 8)
    (h3 : dist bm p < 5 / 8) (h4 : dist bp q < 5 / 8)
    (h5 : dist b0 p < 5 / 8 ∨ dist b0 q < 5 / 8)
    (h6 : dist c2 bm < 5 / 8 ∨ dist c2 b0 < 5 / 8 ∨ dist c2 bp < 5 / 8)
    (h7 : dist c1 bm < 5 / 8 ∨ dist c1 b0 < 5 / 8 ∨ dist c1 bp < 5 / 8) : False := by
  rcases h5 with h5 | h5
  · rcases h6 with h | h | h
    · linarith [dist_triangle4 p bm c2 q, dist_comm p bm, dist_comm bm c2]
    · linarith [dist_triangle4 p b0 c2 q, dist_comm p b0, dist_comm b0 c2]
    · linarith [dist_triangle c1 p c2, dist_triangle4 p b0 bp c2, dist_comm p b0, dist_comm bp c2]
  · rcases h7 with h | h | h
    · linarith [dist_triangle c1 bm c2, dist_triangle4 bm b0 q c2, dist_comm q c2]
    · linarith [dist_triangle4 p c1 b0 q, dist_comm p c1]
    · linarith [dist_triangle4 p c1 bp q, dist_comm p c1]

lemma final {Z : Type} [MetricSpace Z] (gA : SA → Z) (gB : SB → Z) (gC : SC → Z)
    (hA : Isometry gA) (hB : Isometry gB) (hC : Isometry gC)
    (hCA : ∀ x : SC, ∃ y : SA, dist (gC x) (gA y) < 5 / 8)
    (hBA : ∀ x : SB, ∃ y : SA, dist (gB x) (gA y) < 5 / 8)
    (hCB : ∀ x : SC, ∃ y : SB, dist (gC x) (gB y) < 5 / 8) : False := by
  have nCA : ∀ x : SC, dist (gC x) (gA ⟨0, by simp⟩) < 5 / 8 ∨
      dist (gC x) (gA ⟨2, by simp⟩) < 5 / 8 := by
    intro x
    obtain ⟨⟨y, hy⟩, h⟩ := hCA x
    have hy' : y = 0 ∨ y = 2 := by simpa [SA] using hy
    rcases hy' with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have nBA : ∀ x : SB, dist (gB x) (gA ⟨0, by simp⟩) < 5 / 8 ∨
      dist (gB x) (gA ⟨2, by simp⟩) < 5 / 8 := by
    intro x
    obtain ⟨⟨y, hy⟩, h⟩ := hBA x
    have hy' : y = 0 ∨ y = 2 := by simpa [SA] using hy
    rcases hy' with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have nCB : ∀ x : SC, dist (gC x) (gB ⟨-1, by simp⟩) < 5 / 8 ∨
      dist (gC x) (gB ⟨0, by simp⟩) < 5 / 8 ∨ dist (gC x) (gB ⟨1, by simp⟩) < 5 / 8 := by
    intro x
    obtain ⟨⟨y, hy⟩, h⟩ := hCB x
    have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by simpa [SB] using hy
    rcases hy' with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hpq : dist (gA ⟨0, by simp⟩) (gA ⟨2, by simp⟩) = 2 := by
    rw [hA.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hb1 : dist (gB ⟨-1, by simp⟩) (gB ⟨0, by simp⟩) = 1 := by
    rw [hB.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hb2 : dist (gB ⟨0, by simp⟩) (gB ⟨1, by simp⟩) = 1 := by
    rw [hB.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hb3 : dist (gB ⟨-1, by simp⟩) (gB ⟨1, by simp⟩) = 2 := by
    rw [hB.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hc : dist (gC ⟨-1, by simp⟩) (gC ⟨2, by simp⟩) = 3 := by
    rw [hC.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  generalize gA ⟨0, by simp⟩ = p at *
  generalize gA ⟨2, by simp⟩ = q at *
  have n0 := nBA ⟨0, by simp⟩
  have nm := nBA ⟨-1, by simp⟩
  have np := nBA ⟨1, by simp⟩
  have m1 := nCA ⟨-1, by simp⟩
  have m2 := nCA ⟨2, by simp⟩
  have k1 := nCB ⟨-1, by simp⟩
  have k2 := nCB ⟨2, by simp⟩
  generalize gB ⟨-1, by simp⟩ = bm at *
  generalize gB ⟨0, by simp⟩ = b0 at *
  generalize gB ⟨1, by simp⟩ = bp at *
  generalize gC ⟨-1, by simp⟩ = c1 at *
  generalize gC ⟨2, by simp⟩ = c2 at *
  have hqp : dist q p = 2 := by rw [dist_comm]; exact hpq
  have hb1' : dist bp b0 = 1 := by rw [dist_comm]; exact hb2
  have hb2' : dist b0 bm = 1 := by rw [dist_comm]; exact hb1
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
  · linarith [dist_triangle c1 p c2, dist_comm p c2]
  · rcases nm with nm | nm <;> rcases np with np | np
    · linarith [dist_triangle bm p bp, dist_comm p bp]
    · exact core p q bm b0 bp c1 c2 hpq hb1 hb2 hc m1 m2 nm np n0 k2 k1
    · exact core p q bp b0 bm c1 c2 hpq hb1' hb2' hc m1 m2 np nm n0 (by tauto) (by tauto)
    · linarith [dist_triangle bm q bp, dist_comm q bp]
  · rcases nm with nm | nm <;> rcases np with np | np
    · linarith [dist_triangle bm p bp, dist_comm p bp]
    · exact core q p bp b0 bm c1 c2 hqp hb1' hb2' hc m1 m2 np nm (by tauto) (by tauto) (by tauto)
    · exact core q p bm b0 bp c1 c2 hqp hb1 hb2 hc m1 m2 nm np (by tauto) k2 k1
    · linarith [dist_triangle bm q bp, dist_comm q bp]
  · linarith [dist_triangle c1 q c2, dist_comm q c2]

/-- The sequence `A, B, C, C, C, ...`. -/
noncomputable def Xs : ℕ → GHSpace
  | 0 => toGHSpace SA
  | 1 => toGHSpace SB
  | _ => toGHSpace SC

lemma Xs_tendsto : Filter.Tendsto Xs Filter.atTop (nhds (toGHSpace SC)) := by
  apply tendsto_atTop_of_eventually_const (i₀ := 2)
  intro i hi
  match i, hi with
  | (k + 2), _ => rfl

lemma contra {Z : Type} [MetricSpace Z] (fA : (toGHSpace SA).Rep → Z)
    (fB : (toGHSpace SB).Rep → Z) (fC : (toGHSpace SC).Rep → Z)
    (hA : Isometry fA) (hB : Isometry fB) (hC : Isometry fC)
    (HCA : hausdorffDist (range fC) (range fA) ≤ 1 / 2)
    (HBA : hausdorffDist (range fB) (range fA) ≤ 1 / 2)
    (HCB : hausdorffDist (range fC) (range fB) ≤ 1 / 2) : False := by
  obtain ⟨gA, hgA, rA⟩ := transport _ SA rfl fA hA
  obtain ⟨gB, hgB, rB⟩ := transport _ SB rfl fB hB
  obtain ⟨gC, hgC, rC⟩ := transport _ SC rfl fC hC
  rw [← rA, ← rC] at HCA
  rw [← rA, ← rB] at HBA
  rw [← rB, ← rC] at HCB
  exact final gA gB gC hgA hgB hgC (near gC gA hgC hgA HCA) (near gB gA hgB hgA HBA)
    (near gC gB hgC hgB HCB)

end OMA.MO406482

open OMA.MO406482 OMA.S_mo_406482 GromovHausdorff Metric Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406482.main) := by
  have d20 : dist (Xs 2) (Xs 0) ≤ 1 / 2 := by rw [dist_comm]; exact ghAC
  have d10 : dist (Xs 1) (Xs 0) ≤ 1 / 2 := by rw [dist_comm]; exact ghAB
  have d21 : dist (Xs 2) (Xs 1) ≤ 1 / 2 := by rw [dist_comm]; exact ghBC
  rintro (h | h)
  · obtain ⟨Z, mZ, f, hf, hH⟩ := h Xs (toGHSpace SC) Xs_tendsto
    exact contra (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2) ((hH 2 0).trans_le d20)
      ((hH 1 0).trans_le d10) ((hH 2 1).trans_le d21)
  · obtain ⟨Z, mZ, f, hf, hH⟩ := h 3 (fun n => Xs n)
    exact contra (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2) ((hH 2 0).trans_le d20)
      ((hH 1 0).trans_le d10) ((hH 2 1).trans_le d21)
