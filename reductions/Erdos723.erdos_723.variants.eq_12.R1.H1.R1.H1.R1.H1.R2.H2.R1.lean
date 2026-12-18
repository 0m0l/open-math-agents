import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2

-- Reduction Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R2.H2
-- Credit: @TeranUpchurch (with Claude Code, claude-opus-5-5)

/-!
# Free corner configurations give the missing line

Call a point light when it lies on exactly eleven of the old lines. A *corner configuration* is a
point `q` on `13 - k ≥ 1` old lines together with a set `X` of `k ≥ 1` light points (the corners)
that are pairwise unjoined and unjoined to `q`. It is *free* when no point outside `X` is unjoined
to `q` and to two different corners. A free corner configuration gives a new line: `q`, one corner
`x₀`, and the eleven points outside `X` unjoined to both `q` and `x₀`. The proof is elementary
counting:

* a point on `r ≥ 1` lines has `156 - 12 r` unjoined points, and an old line missing it meets them
  `13 - r` times;
* a light point and an unjoined point on `r` lines have `23 - r` common unjoined points;
* hence each corner has a block of exactly eleven points outside `X` unjoined to it and to `q`;
  freeness makes the blocks disjoint, so the points unjoined to `q` are `X` and the `k` blocks;
* the points unjoined to a corner but joined to `q` (other than `q`) are the same `13 - k` points
  for every corner;
* an old line missing `q` and all corners therefore meets every block the same number of times,
  and these numbers add up to `k`, so it meets each block once. Lines through `q`, through `x₀`
  or through another corner are immediate.

For `k = 2` and a light `q` this is a free light triangle. The configuration is the trace of a
completed plane: `q` with its `k` missing lines, and a missing line through none of them meeting them
in light points. In a plane completed from 138 lines with no point of deficit one, such a
configuration always exists: a missing line `M` has deficit sum 31 over 13 points of deficit at
least two, so at most ten other missing lines pass through heavy points of `M`, and some point of
a missing line through a light point of `M` lies on none of them. The two hypotheses below are the
remaining cases, at 138 and at 137 old lines, in which no corner configuration is free.
-/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1

open Finset

/-- The residual case at 138 lines: no free corner configuration. -/
def H1 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 138 →
    ((∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    (∀ (q : Fin 157) (X : Finset (Fin 157)), X.Nonempty → 0 < (S.filter (q ∈ ·)).card →
      (S.filter (q ∈ ·)).card + X.card = 13 → (∀ x ∈ X, (S.filter (x ∈ ·)).card = 11) →
      (∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b) →
      ∃ z : Fin 157, z ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧
        (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, y ∈ b → z ∉ b) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)

/-- The residual case at 137 lines: no free corner configuration. -/
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 137 →
    ((∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    (∀ (q : Fin 157) (X : Finset (Fin 157)), X.Nonempty → 0 < (S.filter (q ∈ ·)).card →
      (S.filter (q ∈ ·)).card + X.card = 13 → (∀ x ∈ X, (S.filter (x ∈ ·)).card = 11) →
      (∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b) →
      ∃ z : Fin 157, z ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧
        (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, y ∈ b → z ∉ b) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)

variable {S : Finset (Finset (Fin 157))}

theorem meet_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) : (b ∩ c).card = 1 := by
  obtain ⟨x, hx, hu⟩ := hax.2 b hb c hc hbc
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_inter, mem_singleton]
  exact ⟨fun h => hu y h, fun h => h ▸ hx⟩

theorem eq_of_mem_two (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {c d : Finset (Fin 157)} (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    {u z : Fin 157} (huc : u ∈ c) (hud : u ∈ d) (hzc : z ∈ c) (hzd : z ∈ d) : z = u := by
  obtain ⟨x, _, hu⟩ := hax.2 c hc d hd hcd
  rw [hu z ⟨hzc, hzd⟩, hu u ⟨huc, hud⟩]

theorem unique_of_card {b c : Finset (Fin 157)} (h : (b ∩ c).card = 1) : ∃! x, x ∈ b ∧ x ∈ c := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hmem : ∀ y, y ∈ b ∧ y ∈ c ↔ y = a := by
    intro y
    rw [← mem_inter, ha, mem_singleton]
  exact ⟨a, (hmem a).2 rfl, fun y hy => (hmem y).1 hy⟩


/-- A line missing a point on `r` lines meets its unjoined points `13 - r` times. -/
theorem line_meets_nbr (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u : Fin 157} {r : ℕ} (hu : (S.filter (u ∈ ·)).card = r)
    {b : Finset (Fin 157)} (hb : b ∈ S) (hub : u ∉ b) :
    (b.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c).card + r = 13 := by
  have hcov : ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c).card = r := by
    rw [card_biUnion]
    · have hone : ∀ c ∈ S.filter (u ∈ ·), (b ∩ c).card = 1 := by
        intro c hc
        rw [mem_filter] at hc
        exact meet_card hax hb hc.1 (fun h => hub (h ▸ hc.2))
      rw [sum_congr rfl hone, sum_const, hu, smul_eq_mul, mul_one]
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_inter] at hz hz'
      have := eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2 hz'.2
      exact hub (this ▸ hz.1)
  have hsub : ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c) ⊆ b := by
    intro z hz
    rw [mem_biUnion] at hz
    obtain ⟨c, _, hz⟩ := hz
    exact (mem_inter.1 hz).1
  have heq : (b.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c) =
      b \ ((S.filter (u ∈ ·)).biUnion fun c => b ∩ c) := by
    ext z
    simp only [mem_filter, mem_sdiff, mem_biUnion, mem_inter]
    constructor
    · rintro ⟨hzb, h⟩
      refine ⟨hzb, ?_⟩
      rintro ⟨c, ⟨hc, huc⟩, -, hzc⟩
      exact h c hc huc hzc
    · rintro ⟨hzb, h⟩
      exact ⟨hzb, fun c hc huc hzc => h ⟨c, ⟨hc, huc⟩, hzb, hzc⟩⟩
  have hle := card_le_card hsub
  rw [hcov, hax.1 b hb] at hle
  rw [heq, card_sdiff_of_subset hsub, hax.1 b hb, hcov]
  omega

/-- A point on `r ≥ 1` lines has `156 - 12 r` unjoined points. -/
theorem nbr_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u : Fin 157} {r : ℕ} (hu : (S.filter (u ∈ ·)).card = r) (hr : 0 < r) :
    (univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c).card + 12 * r = 156 := by
  have hpen : ((S.filter (u ∈ ·)).biUnion fun c => c.erase u).card = 12 * r := by
    rw [card_biUnion]
    · have h12 : ∀ c ∈ S.filter (u ∈ ·), (c.erase u).card = 12 := by
        intro c hc
        rw [mem_filter] at hc
        rw [card_erase_of_mem hc.2, hax.1 c hc.1]
      rw [sum_congr rfl h12, sum_const, hu, smul_eq_mul, mul_comm]
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_erase] at hz hz'
      exact hz.1 (eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2 hz'.2)
  have hu_not : u ∉ ((S.filter (u ∈ ·)).biUnion fun c => c.erase u) := by
    simp [mem_biUnion]
  have hcov : (insert u ((S.filter (u ∈ ·)).biUnion fun c => c.erase u)).card = 12 * r + 1 := by
    rw [card_insert_of_notMem hu_not, hpen]
  have hne : (S.filter (u ∈ ·)).Nonempty := by
    rw [← card_pos, hu]
    exact hr
  have heq : (univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c) =
      univ \ insert u ((S.filter (u ∈ ·)).biUnion fun c => c.erase u) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_biUnion, mem_erase]
    constructor
    · intro h
      rintro (rfl | ⟨c, ⟨hc, huc⟩, -, hzc⟩)
      · obtain ⟨c, hc⟩ := hne
        rw [mem_filter] at hc
        exact h c hc.1 hc.2 hc.2
      · exact h c hc huc hzc
    · intro h c hc huc hzc
      apply h
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨c, ⟨hc, huc⟩, hzu, hzc⟩
  have hle := card_le_univ (insert u ((S.filter (u ∈ ·)).biUnion fun c => c.erase u))
  rw [Fintype.card_fin, hcov] at hle
  rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcov]
  omega

/-- A point on eleven lines and an unjoined point on `r ≥ 1` lines have `23 - r` common
unjoined points. -/
theorem common_nbr_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {u w : Fin 157} {r : ℕ} (hu : (S.filter (u ∈ ·)).card = 11) (hw : (S.filter (w ∈ ·)).card = r)
    (hr : 0 < r) (huw : ∀ c ∈ S, u ∈ c → w ∉ c) :
    (univ.filter fun z => (∀ c ∈ S, u ∈ c → z ∉ c) ∧ ∀ c ∈ S, w ∈ c → z ∉ c).card + r = 23 := by
  have hJ : ((S.filter (w ∈ ·)).biUnion fun c =>
      (c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w).card = r := by
    rw [card_biUnion]
    · have h1 : ∀ c ∈ S.filter (w ∈ ·),
          ((c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w).card = 1 := by
        intro c hc
        rw [mem_filter] at hc
        have huc : u ∉ c := fun h => huw c hc.1 h hc.2
        have hwmem : w ∈ c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d := by
          rw [mem_filter]
          exact ⟨hc.2, huw⟩
        have := line_meets_nbr hax hu hc.1 huc
        rw [card_erase_of_mem hwmem]
        omega
      rw [sum_congr rfl h1, sum_const, hw, smul_eq_mul, mul_one]
    · intro c hc d hd hcd
      simp only [Function.onFun]
      rw [disjoint_left]
      intro z hz hz'
      rw [mem_coe, mem_filter] at hc hd
      rw [mem_erase, mem_filter] at hz hz'
      exact hz.1 (eq_of_mem_two hax hc.1 hd.1 hcd hc.2 hd.2 hz.2.1 hz'.2.1)
  have hwlines : (S.filter (w ∈ ·)).Nonempty := by
    rw [← card_pos, hw]
    exact hr
  set Nu := univ.filter fun z => ∀ c ∈ S, u ∈ c → z ∉ c with hNu
  set J := (S.filter (w ∈ ·)).biUnion fun c =>
      (c.filter fun z => ∀ d ∈ S, u ∈ d → z ∉ d).erase w with hJdef
  set X := univ.filter fun z => (∀ c ∈ S, u ∈ c → z ∉ c) ∧ ∀ c ∈ S, w ∈ c → z ∉ c with hX
  have hwJ : w ∉ J := by
    rw [hJdef]
    simp [mem_biUnion]
  have hwX : w ∉ X := by
    rw [hX, mem_filter]
    rintro ⟨-, -, h⟩
    obtain ⟨c, hc⟩ := hwlines
    rw [mem_filter] at hc
    exact h c hc.1 hc.2 hc.2
  have hJX : Disjoint J X := by
    rw [disjoint_left]
    intro z hz hzX
    rw [hJdef, mem_biUnion] at hz
    obtain ⟨c, hc, hz⟩ := hz
    rw [mem_erase, mem_filter] at hz
    rw [mem_filter] at hc
    rw [hX, mem_filter] at hzX
    exact hzX.2.2 c hc.1 hc.2 hz.2.1
  have hsplit : Nu = insert w (J ∪ X) := by
    ext z
    simp only [hNu, hJdef, hX, mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_biUnion,
      mem_erase]
    constructor
    · intro hz
      by_cases hzw : z = w
      · exact Or.inl hzw
      · right
        by_cases hj : ∃ c ∈ S, w ∈ c ∧ z ∈ c
        · obtain ⟨c, hc, hwc, hzc⟩ := hj
          exact Or.inl ⟨c, ⟨hc, hwc⟩, hzw, hzc, hz⟩
        · exact Or.inr ⟨hz, fun c hc hwc hzc => hj ⟨c, hc, hwc, hzc⟩⟩
    · rintro (rfl | ⟨c, -, -, -, hz⟩ | ⟨hz, -⟩)
      · exact huw
      · exact hz
      · exact hz
  have hcard : Nu.card + 12 * 11 = 156 := nbr_card hax hu (by norm_num)
  rw [hsplit, card_insert_of_notMem (by rw [mem_union]; tauto),
    card_union_of_disjoint hJX, hJ] at hcard
  omega

/-- The points unjoined to a light point `x` but joined to an unjoined point `q` on `r` lines,
other than `q`, number exactly `r`. -/
theorem rest_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {q x : Fin 157} {r : ℕ} (hq : (S.filter (q ∈ ·)).card = r) (hr : 0 < r)
    (hx : (S.filter (x ∈ ·)).card = 11) (hxq : ∀ b ∈ S, x ∈ b → q ∉ b) :
    (univ.filter fun z => z ≠ q ∧ (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ¬ ∀ b ∈ S, q ∈ b → z ∉ b).card
      = r := by
  set Nx := univ.filter fun z => ∀ b ∈ S, x ∈ b → z ∉ b with hNx
  set C := univ.filter fun z => (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, q ∈ b → z ∉ b with hC
  set R := univ.filter fun z => z ≠ q ∧ (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ¬ ∀ b ∈ S, q ∈ b → z ∉ b
    with hR
  have h1 : Nx.card + 12 * 11 = 156 := nbr_card hax hx (by norm_num)
  have h2 : C.card + r = 23 := common_nbr_card hax hx hq hr hxq
  have hqC : q ∉ C ∪ R := by
    rw [mem_union, hC, hR, mem_filter, mem_filter]
    rintro (⟨-, -, h⟩ | ⟨-, h, -⟩)
    · obtain ⟨c, hc⟩ : (S.filter (q ∈ ·)).Nonempty := by
        rw [← card_pos, hq]
        exact hr
      rw [mem_filter] at hc
      exact h c hc.1 hc.2 hc.2
    · exact h rfl
  have hCR : Disjoint C R := by
    rw [disjoint_left]
    intro z hz hz'
    rw [hC, mem_filter] at hz
    rw [hR, mem_filter] at hz'
    exact hz'.2.2.2 hz.2.2
  have heq : Nx = insert q (C ∪ R) := by
    ext z
    simp only [hNx, hC, hR, mem_filter, mem_univ, true_and, mem_insert, mem_union]
    constructor
    · intro hz
      by_cases hzq : z = q
      · exact Or.inl hzq
      · by_cases hj : ∀ b ∈ S, q ∈ b → z ∉ b
        · exact Or.inr (Or.inl ⟨hz, hj⟩)
        · exact Or.inr (Or.inr ⟨hzq, hz, hj⟩)
    · rintro (rfl | ⟨hz, -⟩ | ⟨-, hz, -⟩)
      · exact hxq
      · exact hz
      · exact hz
  rw [heq, card_insert_of_notMem hqC, card_union_of_disjoint hCR] at h1
  omega

/-- The block of a corner: points outside the corners unjoined to `q` and to that corner. -/
theorem block_card (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {q : Fin 157} {X : Finset (Fin 157)} {r : ℕ}
    (hq : (S.filter (q ∈ ·)).card = r) (hr : 0 < r) (hqk : r + X.card = 13)
    (hXl : ∀ x ∈ X, (S.filter (x ∈ ·)).card = 11)
    (hqX : ∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b)
    {x : Fin 157} (hx : x ∈ X) :
    (univ.filter fun z => z ∉ X ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧ ∀ b ∈ S, x ∈ b → z ∉ b).card
      = 11 := by
  have hxq : ∀ b ∈ S, x ∈ b → q ∉ b := fun b hb hxb hqb => hqX x hx b hb hqb hxb
  have hC : (univ.filter fun z => (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, q ∈ b → z ∉ b).card + r
      = 23 := common_nbr_card hax (hXl x hx) hq hr hxq
  have hsplit : (univ.filter fun z => (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, q ∈ b → z ∉ b) =
      X.erase x ∪
        (univ.filter fun z => z ∉ X ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧ ∀ b ∈ S, x ∈ b → z ∉ b) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hwX : w ∈ X
      · refine Or.inl ⟨?_, hwX⟩
        intro hwx
        obtain ⟨c, hc⟩ : (S.filter (x ∈ ·)).Nonempty := by
          rw [← card_pos, hXl x hx]
          norm_num
        rw [mem_filter] at hc
        exact h1 c hc.1 hc.2 (by rw [hwx]; exact hc.2)
      · exact Or.inr ⟨hwX, h2, h1⟩
    · rintro (⟨hwx, hwX⟩ | ⟨-, h2, h1⟩)
      · exact ⟨hXX x hx w hwX (Ne.symm hwx), hqX w hwX⟩
      · exact ⟨h1, h2⟩
  have hdis : Disjoint (X.erase x)
      (univ.filter fun z => z ∉ X ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧ ∀ b ∈ S, x ∈ b → z ∉ b) := by
    rw [disjoint_left]
    intro w hw hw'
    rw [mem_filter] at hw'
    exact hw'.2.1 (mem_of_mem_erase hw)
  rw [hsplit, card_union_of_disjoint hdis, card_erase_of_mem hx] at hC
  have : 1 ≤ X.card := card_pos.2 ⟨x, hx⟩
  omega

/-- In a free corner configuration, a point other than `q` that is unjoined to one corner and
joined to `q` is unjoined to every other corner. -/
theorem rest_sub (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {q : Fin 157} {X : Finset (Fin 157)} {r : ℕ}
    (hq : (S.filter (q ∈ ·)).card = r) (hr : 0 < r) (hqk : r + X.card = 13)
    (hXl : ∀ x ∈ X, (S.filter (x ∈ ·)).card = 11)
    (hqX : ∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b)
    (hfree : ∀ z, z ∉ X → ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (∀ b ∈ S, q ∈ b → z ∉ b) →
      (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) → False)
    {x y : Fin 157} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    {z : Fin 157} (hzq : z ≠ q) (hzx : ∀ b ∈ S, x ∈ b → z ∉ b)
    (hzj : ¬ ∀ b ∈ S, q ∈ b → z ∉ b) :
    ∀ b ∈ S, y ∈ b → z ∉ b := by
  have hxq : ∀ b ∈ S, x ∈ b → q ∉ b := fun b hb hxb hqb => hqX x hx b hb hqb hxb
  have hyq : ∀ b ∈ S, y ∈ b → q ∉ b := fun b hb hyb hqb => hqX y hy b hb hqb hyb
  have hqXn : q ∉ X := by
    intro h
    obtain ⟨c, hc⟩ : (S.filter (q ∈ ·)).Nonempty := by
      rw [← card_pos, hq]
      exact hr
    rw [mem_filter] at hc
    exact hqX q h c hc.1 hc.2 hc.2
  have online : ∀ p ∈ X, ∃ c ∈ S, p ∈ c := by
    intro p hp
    obtain ⟨c, hc⟩ : (S.filter (p ∈ ·)).Nonempty := by
      rw [← card_pos, hXl p hp]
      norm_num
    rw [mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩
  set R := univ.filter fun w => w ≠ q ∧ (∀ b ∈ S, x ∈ b → w ∉ b) ∧ ¬ ∀ b ∈ S, q ∈ b → w ∉ b
    with hR
  set D := univ.filter fun w => w ∉ insert q X ∧ (∀ b ∈ S, x ∈ b → w ∉ b) ∧
    ∀ b ∈ S, y ∈ b → w ∉ b with hD
  set C := univ.filter fun w => (∀ b ∈ S, x ∈ b → w ∉ b) ∧ ∀ b ∈ S, y ∈ b → w ∉ b with hC
  have hDR : D ⊆ R := by
    intro w hw
    rw [hD, mem_filter, mem_insert, not_or] at hw
    rw [hR, mem_filter]
    exact ⟨mem_univ _, hw.2.1.1, hw.2.2.1,
      fun hwq => hfree w hw.2.1.2 x hx y hy hxy hwq hw.2.2.1 hw.2.2.2⟩
  have hRcard : R.card = r := rest_card hax hq hr (hXl x hx) hxq
  have hCcard : C.card + 11 = 23 :=
    common_nbr_card hax (hXl x hx) (hXl y hy) (by norm_num) (hXX x hx y hy hxy)
  have hyx : y ∈ X.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  have hEcard : ((X.erase x).erase y).card + 2 = X.card := by
    rw [card_erase_of_mem hyx, card_erase_of_mem hx]
    have : 2 ≤ X.card := by
      have h2 : ({x, y} : Finset (Fin 157)) ⊆ X := by
        intro w hw
        rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hx
        · exact hy
      have := card_le_card h2
      rw [card_pair hxy] at this
      exact this
    omega
  have hqE : q ∉ (X.erase x).erase y := fun h => hqXn (mem_of_mem_erase (mem_of_mem_erase h))
  have hED : Disjoint (insert q ((X.erase x).erase y)) D := by
    rw [disjoint_left]
    intro w hw hw'
    rw [hD, mem_filter] at hw'
    apply hw'.2.1
    rw [mem_insert] at hw ⊢
    rcases hw with h | h
    · exact Or.inl h
    · exact Or.inr (mem_of_mem_erase (mem_of_mem_erase h))
  have hsplit : C = insert q ((X.erase x).erase y) ∪ D := by
    ext w
    simp only [hC, hD, mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hwq : w = q
      · exact Or.inl (Or.inl hwq)
      · by_cases hwX : w ∈ X
        · refine Or.inl (Or.inr ⟨?_, ?_, hwX⟩)
          · intro hwy
            obtain ⟨c, hc, hyc⟩ := online y hy
            exact h2 c hc hyc (by rw [hwy]; exact hyc)
          · intro hwx
            obtain ⟨c, hc, hxc⟩ := online x hx
            exact h1 c hc hxc (by rw [hwx]; exact hxc)
        · exact Or.inr ⟨fun h => h.elim hwq hwX, h1, h2⟩
    · rintro ((rfl | ⟨hwy, hwx, hwX⟩) | ⟨-, h1, h2⟩)
      · exact ⟨hxq, hyq⟩
      · exact ⟨hXX x hx w hwX (Ne.symm hwx), hXX y hy w hwX (Ne.symm hwy)⟩
      · exact ⟨h1, h2⟩
  have hDcard : D.card = r := by
    rw [hsplit, card_union_of_disjoint hED, card_insert_of_notMem hqE] at hCcard
    omega
  have hDR' : D = R := eq_of_subset_of_card_le hDR (by rw [hRcard, hDcard])
  have hzR : z ∈ R := by
    rw [hR, mem_filter]
    exact ⟨mem_univ _, hzq, hzx, hzj⟩
  rw [← hDR', hD, mem_filter] at hzR
  exact hzR.2.2.2

/-- In a free corner configuration, the points unjoined to `q` are the corners and their blocks. -/
theorem cover (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {q : Fin 157} {X : Finset (Fin 157)} {r : ℕ}
    (hq : (S.filter (q ∈ ·)).card = r) (hr : 0 < r) (hqk : r + X.card = 13)
    (hXl : ∀ x ∈ X, (S.filter (x ∈ ·)).card = 11)
    (hqX : ∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b)
    (hfree : ∀ z, z ∉ X → ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (∀ b ∈ S, q ∈ b → z ∉ b) →
      (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) → False)
    {z : Fin 157} (hzq : ∀ b ∈ S, q ∈ b → z ∉ b) (hzX : z ∉ X) :
    ∃ y ∈ X, ∀ b ∈ S, y ∈ b → z ∉ b := by
  have hU : (X.biUnion fun y =>
      univ.filter fun w => w ∉ X ∧ (∀ b ∈ S, q ∈ b → w ∉ b) ∧ ∀ b ∈ S, y ∈ b → w ∉ b).card
      = X.card * 11 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun y hy => block_card hax hq hr hqk hXl hqX hXX hy, sum_const,
        smul_eq_mul]
    · intro y hy y' hy' hyy
      simp only [Function.onFun]
      rw [disjoint_left]
      intro w hw hw'
      rw [mem_filter] at hw hw'
      exact hfree w hw.2.1 y hy y' hy' hyy hw.2.2.1 hw.2.2.2 hw'.2.2.2
  have hXU : Disjoint X (X.biUnion fun y =>
      univ.filter fun w => w ∉ X ∧ (∀ b ∈ S, q ∈ b → w ∉ b) ∧ ∀ b ∈ S, y ∈ b → w ∉ b) := by
    rw [disjoint_left]
    intro w hw hw'
    rw [mem_biUnion] at hw'
    obtain ⟨y, -, hw'⟩ := hw'
    rw [mem_filter] at hw'
    exact hw'.2.1 hw
  have hsub : X ∪ (X.biUnion fun y =>
      univ.filter fun w => w ∉ X ∧ (∀ b ∈ S, q ∈ b → w ∉ b) ∧ ∀ b ∈ S, y ∈ b → w ∉ b) ⊆
      univ.filter fun w => ∀ b ∈ S, q ∈ b → w ∉ b := by
    intro w hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_union, mem_biUnion] at hw
    rcases hw with h | ⟨y, -, h⟩
    · exact hqX w h
    · rw [mem_filter] at h
      exact h.2.2.1
  have hN := nbr_card hax hq hr
  have heq := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hXU, hU]; omega)
  have hz : z ∈ univ.filter fun w => ∀ b ∈ S, q ∈ b → w ∉ b := by
    rw [mem_filter]
    exact ⟨mem_univ _, hzq⟩
  rw [← heq, mem_union, mem_biUnion] at hz
  rcases hz with h | ⟨y, hy, h⟩
  · exact absurd h hzX
  · rw [mem_filter] at h
    exact ⟨y, hy, h.2.2.2⟩

/-- **Corner lemma.** Let `q` lie on `13 - k` old lines and let `X` be `k ≥ 1` points on eleven
lines each, pairwise unjoined and unjoined to `q`, such that no point outside `X` is unjoined to
`q` and to two corners. Then `q`, one corner `x₀` and the eleven points outside `X` unjoined to
both form a new line. -/
theorem extend_of_corners
    (hax : (∀ b ∈ S, b.card = 13) ∧ ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {q : Fin 157} {X : Finset (Fin 157)} (hX : X.Nonempty)
    (hq0 : 0 < (S.filter (q ∈ ·)).card) (hqk : (S.filter (q ∈ ·)).card + X.card = 13)
    (hXl : ∀ x ∈ X, (S.filter (x ∈ ·)).card = 11)
    (hqX : ∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b)
    (hfree : ∀ z, z ∉ X → ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (∀ b ∈ S, q ∈ b → z ∉ b) →
      (∀ b ∈ S, x ∈ b → z ∉ b) → (∀ b ∈ S, y ∈ b → z ∉ b) → False) :
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = S.card + 1 ∧
      ((∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) := by
  obtain ⟨r, hq⟩ : ∃ r, (S.filter (q ∈ ·)).card = r := ⟨_, rfl⟩
  rw [hq] at hq0 hqk
  obtain ⟨x₀, hx₀⟩ := hX
  have hk0 : 0 < X.card := card_pos.2 ⟨x₀, hx₀⟩
  have hqline : ∃ c ∈ S, q ∈ c := by
    obtain ⟨c, hc⟩ : (S.filter (q ∈ ·)).Nonempty := by
      rw [← card_pos, hq]
      exact hq0
    rw [mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩
  have hqXn : q ∉ X := by
    intro h
    obtain ⟨c, hc, hqc⟩ := hqline
    exact hqX q h c hc hqc hqc
  set B := univ.filter fun z => z ∉ X ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧ ∀ b ∈ S, x₀ ∈ b → z ∉ b
    with hB
  have hBcard : B.card = 11 := block_card hax hq hq0 hqk hXl hqX hXX hx₀
  have hx₀B : x₀ ∉ B := by
    rw [hB, mem_filter]
    exact fun h => h.2.1 hx₀
  have hqB : q ∉ insert x₀ B := by
    rw [mem_insert]
    rintro (h | h)
    · exact hqXn (h ▸ hx₀)
    · rw [hB, mem_filter] at h
      obtain ⟨c, hc, hqc⟩ := hqline
      exact h.2.2.1 c hc hqc hqc
  set L := insert q (insert x₀ B) with hL
  have hLcard : L.card = 13 := by
    rw [hL, card_insert_of_notMem hqB, card_insert_of_notMem hx₀B, hBcard]
  have hmeet : ∀ b ∈ S, (b ∩ L).card = 1 := by
    intro b hb
    by_cases hqb : q ∈ b
    · rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext z
      rw [mem_inter, hL, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact h
        · exact absurd (h ▸ hzb) (hqX x₀ hx₀ b hb hqb)
        · rw [hB, mem_filter] at h
          exact absurd hzb (h.2.2.1 b hb hqb)
      · rintro rfl
        exact ⟨hqb, Or.inl rfl⟩
    by_cases hxb : x₀ ∈ b
    · rw [Finset.card_eq_one]
      refine ⟨x₀, ?_⟩
      ext z
      rw [mem_inter, hL, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact absurd (h ▸ hzb) hqb
        · exact h
        · rw [hB, mem_filter] at h
          exact absurd hzb (h.2.2.2 b hb hxb)
      · rintro rfl
        exact ⟨hxb, Or.inr (Or.inl rfl)⟩
    have hbL : b ∩ L = b ∩ B := by
      ext z
      rw [mem_inter, mem_inter, hL, mem_insert, mem_insert]
      constructor
      · rintro ⟨hzb, h | h | h⟩
        · exact absurd (h ▸ hzb) hqb
        · exact absurd (h ▸ hzb) hxb
        · exact ⟨hzb, h⟩
      · rintro ⟨hzb, h⟩
        exact ⟨hzb, Or.inr (Or.inr h)⟩
    rw [hbL]
    have h2 := line_meets_nbr hax (hXl x₀ hx₀) hb hxb
    by_cases hyb : ∃ y ∈ X, y ∈ b
    · -- b passes through another corner `y`
      obtain ⟨y, hy, hyb⟩ := hyb
      have hyx : y ≠ x₀ := fun h => hxb (h ▸ hyb)
      have hymem : y ∈ b.filter fun z => ∀ c ∈ S, x₀ ∈ c → z ∉ c := by
        rw [mem_filter]
        exact ⟨hyb, hXX x₀ hx₀ y hy (Ne.symm hyx)⟩
      have heq : b ∩ B = (b.filter fun z => ∀ c ∈ S, x₀ ∈ c → z ∉ c).erase y := by
        ext z
        rw [mem_inter, hB, mem_filter, mem_erase, mem_filter]
        constructor
        · rintro ⟨hzb, -, hzX, -, hz⟩
          exact ⟨fun h => hzX (h ▸ hy), hzb, hz⟩
        · rintro ⟨hzy, hzb, hz⟩
          have hzX : z ∉ X := by
            intro hzX
            exact hXX y hy z hzX (Ne.symm hzy) b hb hyb hzb
          refine ⟨hzb, mem_univ _, hzX, ?_, hz⟩
          by_contra hj
          have hzq : z ≠ q := fun h => hqb (h ▸ hzb)
          exact rest_sub hax hq hq0 hqk hXl hqX hXX hfree hx₀ hy (Ne.symm hyx) hzq hz hj
            b hb hyb hzb
      rw [heq, card_erase_of_mem hymem]
      omega
    · -- b misses `q` and every corner
      simp only [not_exists, not_and] at hyb
      set R := univ.filter fun z => z ≠ q ∧ (∀ c ∈ S, x₀ ∈ c → z ∉ c) ∧
        ¬ ∀ c ∈ S, q ∈ c → z ∉ c with hR
      have hsplit : ∀ y ∈ X, (b ∩ univ.filter fun z => z ∉ X ∧ (∀ c ∈ S, q ∈ c → z ∉ c) ∧
          ∀ c ∈ S, y ∈ c → z ∉ c).card + (b ∩ R).card = 2 := by
        intro y hy
        have h2y := line_meets_nbr hax (hXl y hy) hb (hyb y hy)
        have hdis : Disjoint (b ∩ univ.filter fun z => z ∉ X ∧ (∀ c ∈ S, q ∈ c → z ∉ c) ∧
            ∀ c ∈ S, y ∈ c → z ∉ c) (b ∩ R) := by
          rw [disjoint_left]
          intro z hz hz'
          rw [mem_inter, mem_filter] at hz
          rw [mem_inter, hR, mem_filter] at hz'
          exact hz'.2.2.2.2 hz.2.2.2.1
        have heq : (b.filter fun z => ∀ c ∈ S, y ∈ c → z ∉ c) =
            (b ∩ univ.filter fun z => z ∉ X ∧ (∀ c ∈ S, q ∈ c → z ∉ c) ∧
              ∀ c ∈ S, y ∈ c → z ∉ c) ∪ (b ∩ R) := by
          ext z
          simp only [hR, mem_filter, mem_union, mem_inter, mem_univ, true_and]
          constructor
          · rintro ⟨hzb, hz⟩
            have hzX : z ∉ X := fun h => hyb z h hzb
            have hzq : z ≠ q := fun h => hqb (h ▸ hzb)
            by_cases hj : ∀ c ∈ S, q ∈ c → z ∉ c
            · exact Or.inl ⟨hzb, hzX, hj, hz⟩
            · refine Or.inr ⟨hzb, hzq, ?_, hj⟩
              by_cases hyx : y = x₀
              · rw [← hyx]
                exact hz
              · exact rest_sub hax hq hq0 hqk hXl hqX hXX hfree hy hx₀ hyx hzq hz hj
          · rintro (⟨hzb, -, -, hz⟩ | ⟨hzb, hzq, hz, hj⟩)
            · exact ⟨hzb, hz⟩
            · refine ⟨hzb, ?_⟩
              by_cases hyx : x₀ = y
              · rw [← hyx]
                exact hz
              · exact rest_sub hax hq hq0 hqk hXl hqX hXX hfree hx₀ hy hyx hzq hz hj
        rw [heq, card_union_of_disjoint hdis] at h2y
        omega
      have hq2 := line_meets_nbr hax hq hb hqb
      have hUq : (b.filter fun z => ∀ c ∈ S, q ∈ c → z ∉ c) = X.biUnion fun y =>
          b ∩ univ.filter fun z => z ∉ X ∧ (∀ c ∈ S, q ∈ c → z ∉ c) ∧ ∀ c ∈ S, y ∈ c → z ∉ c := by
        ext z
        simp only [mem_filter, mem_biUnion, mem_inter, mem_univ, true_and]
        constructor
        · rintro ⟨hzb, hz⟩
          have hzX : z ∉ X := fun h => hyb z h hzb
          obtain ⟨y, hy, hzy⟩ := cover hax hq hq0 hqk hXl hqX hXX hfree hz hzX
          exact ⟨y, hy, hzb, hzX, hz, hzy⟩
        · rintro ⟨y, -, hzb, -, hz, -⟩
          exact ⟨hzb, hz⟩
      rw [hUq, card_biUnion] at hq2
      · have h0 : (b ∩ B).card + (b ∩ R).card = 2 := hsplit x₀ hx₀
        have hconst : ∀ y ∈ X, (b ∩ univ.filter fun z => z ∉ X ∧ (∀ c ∈ S, q ∈ c → z ∉ c) ∧
            ∀ c ∈ S, y ∈ c → z ∉ c).card = (b ∩ B).card := by
          intro y hy
          have h1 := hsplit y hy
          omega
        rw [sum_congr rfl hconst, sum_const, smul_eq_mul] at hq2
        have hm : X.card * (b ∩ B).card = X.card * 1 := by
          rw [mul_one]
          linarith
        exact Nat.eq_of_mul_eq_mul_left hk0 hm
      · intro y hy y' hy' hyy
        simp only [Function.onFun]
        rw [disjoint_left]
        intro z hz hz'
        rw [mem_inter, mem_filter] at hz hz'
        exact hfree z hz.2.2.1 y hy y' hy' hyy hz.2.2.2.1 hz.2.2.2.2 hz'.2.2.2.2
  -- the extended family
  have hLS : L ∉ S := by
    intro h
    have := hmeet L h
    rw [inter_self, hLcard] at this
    exact absurd this (by norm_num)
  refine ⟨insert L S, subset_insert _ _, card_insert_of_notMem hLS, ?_, ?_⟩
  · intro b hb
    rw [mem_insert] at hb
    rcases hb with rfl | hb
    · exact hLcard
    · exact hax.1 b hb
  · intro b hb c hc hbc
    rw [mem_insert] at hb hc
    rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · exact absurd rfl hbc
    · apply unique_of_card
      rw [inter_comm]
      exact hmeet c hc
    · exact unique_of_card (hmeet b hb)
    · exact hax.2 b hb c hc hbc


theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 S hcard hax hno
  by_cases hQ : ∀ (q : Fin 157) (X : Finset (Fin 157)), X.Nonempty → 0 < (S.filter (q ∈ ·)).card →
      (S.filter (q ∈ ·)).card + X.card = 13 → (∀ x ∈ X, (S.filter (x ∈ ·)).card = 11) →
      (∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b) →
      ∃ z : Fin 157, z ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧
        (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, y ∈ b → z ∉ b
  · rcases hcard with h | h
    · exact h2 S h hax hno hQ
    · exact h1 S h hax hno hQ
  · obtain ⟨q, X, hX, hq0, hqk, hXl, hqX, hXX, hfree⟩ : ∃ (q : Fin 157) (X : Finset (Fin 157)),
        X.Nonempty ∧ 0 < (S.filter (q ∈ ·)).card ∧ (S.filter (q ∈ ·)).card + X.card = 13 ∧
        (∀ x ∈ X, (S.filter (x ∈ ·)).card = 11) ∧ (∀ x ∈ X, ∀ b ∈ S, q ∈ b → x ∉ b) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ b ∈ S, x ∈ b → y ∉ b) ∧
        ¬ ∃ z : Fin 157, z ∉ X ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (∀ b ∈ S, q ∈ b → z ∉ b) ∧
          (∀ b ∈ S, x ∈ b → z ∉ b) ∧ ∀ b ∈ S, y ∈ b → z ∉ b := by
      by_contra hne
      apply hQ
      intro q X hX hq0 hqk hXl hqX hXX
      by_contra hz
      exact hne ⟨q, X, hX, hq0, hqk, hXl, hqX, hXX, hz⟩
    exact extend_of_corners hax hX hq0 hqk hXl hqX hXX
      (fun z hz x hx y hy hxy h1 h2 h3 => hfree ⟨z, hz, x, hx, y, hy, hxy, h1, h2, h3⟩)

end OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R2_H2_R1
