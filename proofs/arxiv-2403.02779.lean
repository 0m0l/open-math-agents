import OMAStatements.S_arxiv_2403_02779
import Mathlib

/-!
Proof of Lemma `lem:soul` from arxiv:2403.02779.

1. Geodesic convexity of `closure (B ∩ Γ)`: for `x, y ∈ closure (B ∩ Γ)` and `w ∈ seg x y` with
   `w ≠ x, y`, approximate `x, y` by `x', y' ∈ B ∩ Γ` within `ε = min (dist x w) (dist w y)`; the
   tree inclusion `seg x y ⊆ seg x x' ∪ seg x' y' ∪ seg y' y` forces `w ∈ seg x' y' ⊆ B ∩ Γ`.
2. Existence, uniqueness, and location of nearest points in `Γ` for `x ∈ B`: pick `z ∈ B ∩ Γ`.
   Maximize `dist z ·` on the nonempty compact set `seg z x ∩ Γ` to obtain `m`. For any `w ∈ Γ`,
   maximize `dist m ·` on `seg m x ∩ seg m w` to get the tripod point `u ∈ seg m x ∩ seg m w ∩ seg x w`.
   Then `u ∈ seg m w ⊆ Γ` and `u ∈ seg m x ⊆ seg z x`, with `dist z u = dist z m + dist m u`, so
   maximality of `m` forces `u = m ∈ seg x w`, hence `dist x w = dist x m + dist m w`.
   This yields both uniqueness of the minimizer and `m ∈ seg z x ⊆ B`, hence `m ∈ Γ ∩ B`.
3. `π '' B = Γ ∩ B` follows immediately from (2) and the fact that every `y ∈ Γ ∩ B` uniquely
   minimizes `dist y ·` on `Γ`.
-/

open OMA.S_arxiv_2403_02779 Set

section Helpers

variable {X : Type*} [GeodesicTree X]

private lemma mem_seg_left (x y : X) : x ∈ GeodesicTree.seg x y := by
  obtain ⟨γ, h0, _, himg, _⟩ := GeodesicTree.geod x y
  rw [← himg]
  exact ⟨0, ⟨le_rfl, dist_nonneg⟩, h0⟩

private lemma mem_seg_right (x y : X) : y ∈ GeodesicTree.seg x y := by
  rw [GeodesicTree.seg_symm]
  exact mem_seg_left y x

private lemma dist_add_eq_of_mem_seg {x y w : X} (hw : w ∈ GeodesicTree.seg x y) :
    dist x w + dist w y = dist x y := by
  obtain ⟨γ, h0, h1, himg, hiso⟩ := GeodesicTree.geod x y
  rw [← himg] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  have hdx : dist x (γ s) = s := by
    rw [← h0, hiso 0 ⟨le_rfl, dist_nonneg⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hdy : dist (γ s) y = dist x y - s := by
    calc dist (γ s) y = dist (γ s) (γ (dist x y)) := by rw [h1]
      _ = |s - dist x y| := hiso s hs (dist x y) ⟨dist_nonneg, le_rfl⟩
      _ = dist x y - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

private lemma dist_le_of_mem_seg_left {x y w : X} (hw : w ∈ GeodesicTree.seg x y) :
    dist x w ≤ dist x y := by
  linarith [dist_add_eq_of_mem_seg hw, (dist_nonneg : 0 ≤ dist w y)]

private lemma dist_le_of_mem_seg_right {x y w : X} (hw : w ∈ GeodesicTree.seg x y) :
    dist w y ≤ dist x y := by
  linarith [dist_add_eq_of_mem_seg hw, (dist_nonneg : 0 ≤ dist x w)]

private lemma isCompact_seg (x y : X) : IsCompact (GeodesicTree.seg x y) := by
  obtain ⟨γ, _, _, himg, hiso⟩ := GeodesicTree.geod x y
  rw [← himg]
  have hcont : ContinuousOn γ (Icc 0 (dist x y)) :=
    Metric.continuousOn_iff.mpr fun s hs ε hε =>
      ⟨ε, hε, fun t ht hst => by
        rw [hiso t ht s hs]
        simpa [Real.dist_eq] using hst⟩
  exact isCompact_Icc.image_of_continuousOn hcont

private lemma isClosed_seg (x y : X) : IsClosed (GeodesicTree.seg x y) :=
  (isCompact_seg x y).isClosed

private lemma seg_sub_seg_of_mem {x y m u : X}
    (hm : m ∈ GeodesicTree.seg x y) (hu : u ∈ GeodesicTree.seg m y) :
    u ∈ GeodesicTree.seg x y ∧ dist x u = dist x m + dist m u := by
  have htri : u ∈ GeodesicTree.seg m x ∪ GeodesicTree.seg x y :=
    GeodesicTree.seg_triangle m y x hu
  have h1 := dist_add_eq_of_mem_seg hm
  have h2 := dist_add_eq_of_mem_seg hu
  have hux : u ∈ GeodesicTree.seg x y := by
    rcases htri with hum | huy
    · have h3 := dist_add_eq_of_mem_seg hum
      have hle : dist x y ≤ dist x u + dist u y := dist_triangle x u y
      have hdm : dist m u = 0 := by linarith [dist_comm m x, dist_comm x u, dist_nonneg (x := m) (y := u)]
      have heq : m = u := dist_eq_zero.mp hdm
      rwa [← heq]
    · exact huy
  refine ⟨hux, ?_⟩
  have h3 := dist_add_eq_of_mem_seg hux
  linarith

private lemma tripod_exists (a b c : X) :
    ∃ u : X, u ∈ GeodesicTree.seg a b ∧ u ∈ GeodesicTree.seg a c ∧ u ∈ GeodesicTree.seg b c := by
  let S : Set X := GeodesicTree.seg a b ∩ GeodesicTree.seg a c
  have hSne : S.Nonempty := ⟨a, mem_seg_left a b, mem_seg_left a c⟩
  have hScomp : IsCompact S := (isCompact_seg a b).inter_right (isClosed_seg a c)
  obtain ⟨u, huS, huMax⟩ := hScomp.exists_isMaxOn hSne (continuous_const.dist continuous_id).continuousOn
  refine ⟨u, huS.1, huS.2, ?_⟩
  obtain ⟨γ, h0, h1, himg, hiso⟩ := GeodesicTree.geod a b
  have hu_img : u ∈ γ '' Icc 0 (dist a b) := himg ▸ huS.1
  obtain ⟨s, hs, hus⟩ := hu_img
  have hdu : dist a u = s := by
    rw [← hus, ← h0, hiso 0 ⟨le_rfl, dist_nonneg⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  by_cases hseq : s = dist a b
  · have : u = b := by rw [← hus, hseq, h1]
    rw [this]; exact mem_seg_left b c
  · have hslt : s < dist a b := lt_of_le_of_ne hs.2 hseq
    have ht_mem : ∀ n : ℕ, s + (dist a b - s) / (n + 1 : ℝ) ∈ Icc 0 (dist a b) := fun n => by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
      exact ⟨by linarith [hs.1, div_nonneg (sub_nonneg.mpr hslt.le) hpos.le],
        by linarith [div_le_self (sub_nonneg.mpr hslt.le) hge1]⟩
    have hmem_bc : ∀ n : ℕ, γ (s + (dist a b - s) / (n + 1 : ℝ)) ∈ GeodesicTree.seg b c := fun n => by
      set t := s + (dist a b - s) / (n + 1 : ℝ)
      have ht := ht_mem n
      have hgt : s < t := by
        have : 0 < (dist a b - s) / (n + 1 : ℝ) := div_pos (sub_pos.mpr hslt) (by positivity)
        linarith
      have h_ab : γ t ∈ GeodesicTree.seg a b := himg ▸ ⟨t, ht, rfl⟩
      have h_not_ac : γ t ∉ GeodesicTree.seg a c := fun hac => by
        have hle : dist a (γ t) ≤ dist a u := huMax ⟨h_ab, hac⟩
        have hdt : dist a (γ t) = t := by
          rw [← h0, hiso 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
        linarith
      have htri := GeodesicTree.seg_triangle a b c h_ab
      rcases htri with h | h
      · exact absurd h h_not_ac
      · rwa [GeodesicTree.seg_symm]
    have htend : Filter.Tendsto (fun n : ℕ => γ (s + (dist a b - s) / (n + 1 : ℝ))) Filter.atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((dist a b - s) / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn' : (dist a b - s) / ε < (n + 1 : ℝ) := by
        calc (dist a b - s) / ε < (N : ℝ) := hN
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ < (n + 1 : ℝ) := by linarith
      rw [← hus, hiso _ (ht_mem n) s hs]
      have hdiff : s + (dist a b - s) / (n + 1 : ℝ) - s = (dist a b - s) / (n + 1 : ℝ) := by ring
      rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hslt.le) hpos.le),
        div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hn'
      linarith
    exact (isClosed_seg b c).mem_of_tendsto htend (Filter.Eventually.of_forall hmem_bc)

private lemma soul_closure_inter {A B Γ : Set X}
    (hB : GeodConvex B) (hΓ : IsSoul Γ A) :
    IsSoul (closure (B ∩ Γ)) B := by
  refine ⟨isClosed_closure, closure_mono inter_subset_left, ?_⟩
  intro x hx y hy w hw
  by_cases hwx : w = x
  · rwa [hwx]
  by_cases hwy : w = y
  · rwa [hwy]
  have hdx : 0 < dist x w := dist_pos.mpr (Ne.symm hwx)
  have hdy : 0 < dist w y := dist_pos.mpr hwy
  let ε : ℝ := min (dist x w) (dist w y)
  have hε : 0 < ε := lt_min hdx hdy
  obtain ⟨x', hx'mem, hx'd⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨y', hy'mem, hy'd⟩ := Metric.mem_closure_iff.mp hy ε hε
  have h1 : w ∈ GeodesicTree.seg x x' ∪ GeodesicTree.seg x' y :=
    GeodesicTree.seg_triangle x y x' hw
  have hw_x'y : w ∈ GeodesicTree.seg x' y := by
    rcases h1 with hxx' | hx'y
    · exfalso
      have hle := dist_le_of_mem_seg_left hxx'
      linarith [min_le_left (dist x w) (dist w y)]
    · exact hx'y
  have h2 : w ∈ GeodesicTree.seg x' y' ∪ GeodesicTree.seg y' y :=
    GeodesicTree.seg_triangle x' y y' hw_x'y
  have hw_x'y' : w ∈ GeodesicTree.seg x' y' := by
    rcases h2 with hx'y' | hy'y
    · exact hx'y'
    · exfalso
      have hle := dist_le_of_mem_seg_right hy'y
      rw [dist_comm y' y] at hle
      linarith [min_le_right (dist x w) (dist w y), dist_comm y y']
  exact subset_closure ⟨hB x' hx'mem.1 y' hy'mem.1 hw_x'y', hΓ.2.2 x' hx'mem.2 y' hy'mem.2 hw_x'y'⟩

private lemma proj_exists_unique_mem {A B Γ : Set X}
    (hB : GeodConvex B) (hΓ : IsSoul Γ A) (hne : (B ∩ Γ).Nonempty)
    {x : X} (hx : x ∈ B) :
    ∃ m ∈ Γ ∩ B, (∀ w ∈ Γ, dist x m ≤ dist x w) ∧ (∀ w ∈ Γ, dist x w = dist x m → w = m) := by
  obtain ⟨z, hzB, hzΓ⟩ := hne
  let S : Set X := GeodesicTree.seg z x ∩ Γ
  have hSne : S.Nonempty := ⟨z, mem_seg_left z x, hzΓ⟩
  have hScomp : IsCompact S := (isCompact_seg z x).inter_right hΓ.1
  obtain ⟨m, hmS, hmMax⟩ := hScomp.exists_isMaxOn hSne (continuous_const.dist continuous_id).continuousOn
  have hmB : m ∈ B := hB z hzB x hx hmS.1
  have hdist : ∀ w ∈ Γ, dist x w = dist x m + dist m w := by
    intro w hwΓ
    obtain ⟨u, humx, humw, huxw⟩ := tripod_exists m x w
    have huΓ : u ∈ Γ := hΓ.2.2 m hmS.2 w hwΓ humw
    obtain ⟨huzx, hdz⟩ := seg_sub_seg_of_mem hmS.1 humx
    have hle : dist z u ≤ dist z m := hmMax ⟨huzx, huΓ⟩
    have hmu0 : dist m u = 0 := by linarith [dist_nonneg (x := m) (y := u)]
    have hum : u = m := (dist_eq_zero.mp hmu0).symm
    rw [hum] at huxw
    have := dist_add_eq_of_mem_seg huxw
    linarith [dist_comm w m]
  refine ⟨m, ⟨hmS.2, hmB⟩, ?_, ?_⟩
  · intro w hw
    linarith [hdist w hw, dist_nonneg (x := m) (y := w)]
  · intro w hw heq
    have h0 : dist m w = 0 := by linarith [hdist w hw]
    exact (dist_eq_zero.mp h0).symm

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_02779.main := by
  intro X inst A B Γ _hBA _hA hB hΓ _hΓA hne
  have hsoul := soul_closure_inter hB hΓ
  have huniq : ∀ x ∈ B, ∃! y : X, y ∈ Γ ∧ ∀ w ∈ Γ, dist x y ≤ dist x w := by
    intro x hx
    obtain ⟨m, hmΓB, hmmin, hmuniq⟩ := proj_exists_unique_mem hB hΓ hne hx
    refine ⟨m, ⟨hmΓB.1, hmmin⟩, ?_⟩
    rintro y ⟨hyΓ, hymin⟩
    have heq : dist x y = dist x m := le_antisymm (hymin m hmΓB.1) (hmmin y hyΓ)
    exact hmuniq y hyΓ heq
  refine ⟨hsoul, huniq, ?_⟩
  intro π hπ
  ext y
  constructor
  · rintro ⟨x, hxB, rfl⟩
    obtain ⟨m, hmΓB, hmmin, hmuniq⟩ := proj_exists_unique_mem hB hΓ hne hxB
    have hπx := hπ x hxB
    have heq : dist x (π x) = dist x m := le_antisymm (hπx.2 m hmΓB.1) (hmmin (π x) hπx.1)
    rw [hmuniq (π x) hπx.1 heq]
    exact hmΓB
  · rintro ⟨hyΓ, hyB⟩
    refine ⟨y, hyB, ?_⟩
    have hπy := hπ y hyB
    have h0 : dist y (π y) ≤ 0 := by simpa using hπy.2 y hyΓ
    exact (dist_eq_zero.mp (le_antisymm h0 dist_nonneg)).symm
