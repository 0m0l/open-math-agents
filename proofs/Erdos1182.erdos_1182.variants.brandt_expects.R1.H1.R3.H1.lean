import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3
import Mathlib

/-
# Triangle-free independence number via Shearer's method

We discharge hypothesis H1 of Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R3:
for all sufficiently large n, every triangle-free simple graph C on Fin (2*n - 1)
with maximum degree strictly less than sqrt(12*n) contains an independent set Q
satisfying 12*n <= Q.card^2 and 120*Q.card <= n.

The proof adapts Shearer's 1983 averaging induction on |S| using the smooth,
singularity-free potential g(x) = log(x + 8) / (4 * (x + 8)), which is strictly
decreasing and strictly convex on [0, infinity) and satisfies
(x + 1) * g(x) + (x^2 - x) * g'(x) <= 1 for all x >= 0.
-/

namespace ShearerBound

open Finset Filter SimpleGraph
open scoped BigOperators Classical

private noncomputable def g (x : ℝ) : ℝ :=
  Real.log (x + 8) / (4 * (x + 8))

private noncomputable def g' (x : ℝ) : ℝ :=
  (1 - Real.log (x + 8)) / (4 * (x + 8) ^ 2)

private lemma log_eight_gt_three_halves : (3 : ℝ) / 2 < Real.log 8 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 < 64 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hcube : Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he hpos (by norm_num)
    linarith
  have hlog : (3 : ℝ) < Real.log 64 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact h3
  have h64 : Real.log 64 = 2 * Real.log 8 := by
    have : (64 : ℝ) = 8 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

private lemma log_four_lt_two : Real.log 4 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  nlinarith

private lemma hasDerivAt_g (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (g' x) x := by
  have hu : x + 8 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t + 8) 1 x := (hasDerivAt_id x).add_const 8
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 8)) (1 / (x + 8)) x := by
    simpa [one_div] using h1.log hu
  have hden : HasDerivAt (fun t : ℝ => 4 * (t + 8)) 4 x := by
    simpa using h1.const_mul 4
  have hdiv := hlog.div hden (by positivity)
  have hval : (1 / (x + 8) * (4 * (x + 8)) - Real.log (x + 8) * 4) / (4 * (x + 8)) ^ 2 = g' x := by
    unfold g'
    field_simp [hu]
  rwa [hval] at hdiv

private lemma g'_nonpos {x : ℝ} (hx : 0 ≤ x) : g' x ≤ 0 := by
  unfold g'
  have hlog : (3 : ℝ) / 2 < Real.log (x + 8) :=
    lt_of_lt_of_le log_eight_gt_three_halves (Real.log_le_log (by norm_num) (by linarith))
  have hnum : 1 - Real.log (x + 8) ≤ 0 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

private lemma g'_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g' x ≤ g' y := by
  have hderiv : ∀ t ∈ Set.Icc x y,
      HasDerivAt g' ((2 * Real.log (t + 8) - 3) / (4 * (t + 8) ^ 3)) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hx ht.1
    have hu : t + 8 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => s + 8) 1 t := (hasDerivAt_id t).add_const 8
    have hnum : HasDerivAt (fun s : ℝ => 1 - Real.log (s + 8)) (-(1 / (t + 8))) t := by
      have hl : HasDerivAt (fun s : ℝ => Real.log (s + 8)) (1 / (t + 8)) t := by
        simpa [one_div] using h1.log hu
      exact hl.const_sub 1
    have hsq : HasDerivAt (fun s : ℝ => 4 * (s + 8) ^ 2) (8 * (t + 8)) t := by
      have hp : HasDerivAt (fun s : ℝ => (s + 8) ^ 2) (2 * (t + 8) ^ 1 * 1) t := h1.pow 2
      have h4 := hp.const_mul 4
      have hval : (4 : ℝ) * (2 * (t + 8) ^ 1 * 1) = 8 * (t + 8) := by ring
      rwa [hval] at h4
    have hdiv := hnum.div hsq (by positivity)
    have hval2 : (-(1 / (t + 8)) * (4 * (t + 8) ^ 2) - (1 - Real.log (t + 8)) * (8 * (t + 8))) /
        (4 * (t + 8) ^ 2) ^ 2 = (2 * Real.log (t + 8) - 3) / (4 * (t + 8) ^ 3) := by
      field_simp [hu]
      ring
    rwa [hval2] at hdiv
  have hnonneg : ∀ t ∈ Set.Icc x y, 0 ≤ (2 * Real.log (t + 8) - 3) / (4 * (t + 8) ^ 3) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hx ht.1
    have hlog : (3 : ℝ) / 2 < Real.log (t + 8) :=
      lt_of_lt_of_le log_eight_gt_three_halves (Real.log_le_log (by norm_num) (by linarith))
    exact div_nonneg (by linarith) (by positivity)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn g' (Set.Icc x y) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt g' ((2 * Real.log (t + 8) - 3) / (4 * (t + 8) ^ 3)) t :=
      fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g' _ hlt hcont hdiff
    have hc_nonneg := hnonneg c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hsub : 0 ≤ (g' y - g' x) / (y - x) := by rw [← hslope]; exact hc_nonneg
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have := mul_nonneg hsub (le_of_lt hpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith

private lemma g_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g y ≤ g x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn g (Set.Icc x y) :=
      fun t ht => (hasDerivAt_g t (le_trans hx ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t :=
      fun t ht => hasDerivAt_g t (le_trans hx (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hcn : g' c ≤ 0 := g'_nonpos (le_trans hx (le_of_lt hc.1))
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have : g y - g x ≤ 0 := by
      have h1 : (g y - g x) / (y - x) ≤ 0 := by rw [← hslope]; exact hcn
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
    linarith

private lemma g_convex_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g x + (y - x) * g' x ≤ g y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc x y) :=
      fun t ht => (hasDerivAt_g t (le_trans hx ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t :=
      fun t ht => hasDerivAt_g t (le_trans hx (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hmono : g' x ≤ g' c := g'_mono hx (le_of_lt hc.1)
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have h1 : (y - x) * g' x ≤ (y - x) * g' c := mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
    have h2 : (y - x) * g' c = g y - g x := by
      rw [hslope, mul_div_cancel₀ _ (ne_of_gt hpos)]
    linarith
  · simp
  · have hcont : ContinuousOn g (Set.Icc y x) :=
      fun t ht => (hasDerivAt_g t (le_trans hy ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo y x, HasDerivAt g (g' t) t :=
      fun t ht => hasDerivAt_g t (le_trans hy (le_of_lt ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hdiff
    have hmono : g' c ≤ g' x := g'_mono (le_trans hy (le_of_lt hc.1)) (le_of_lt hc.2)
    have hpos : 0 < x - y := sub_pos.mpr hgt
    have h1 : (x - y) * g' c ≤ (x - y) * g' x := mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
    have h2 : (x - y) * g' c = g x - g y := by
      rw [hslope, mul_div_cancel₀ _ (ne_of_gt hpos)]
    linarith

private lemma shearer_diff_ineq {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) * g x + (x ^ 2 - x) * g' x ≤ 1 := by
  unfold g g'
  set u : ℝ := x + 8 with hu_def
  have hu8 : 8 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hlog_le : Real.log u ≤ u / 4 + 1 := by
    have h1 : Real.log (u / 4) ≤ u / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log u = Real.log (u / 4) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    linarith [log_four_lt_two]
  have hmain : (x + 1) * (Real.log u / (4 * u)) + (x ^ 2 - x) * ((1 - Real.log u) / (4 * u ^ 2))
      = (u ^ 2 - 17 * u + 72 + (10 * u - 72) * Real.log u) / (4 * u ^ 2) := by
    have hx_eq : x = u - 8 := by linarith
    rw [hx_eq]
    field_simp [ne_of_gt hu_pos]
    ring
  rw [hmain, div_le_one (by positivity)]
  have hcoeff : 0 ≤ 10 * u - 72 := by linarith
  have hmul : (10 * u - 72) * Real.log u ≤ (10 * u - 72) * (u / 4 + 1) :=
    mul_le_mul_of_nonneg_left hlog_le hcoeff
  nlinarith

/-- Triangle-free Shearer bound on any induced vertex subset S. -/
private lemma shearer_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ I : Finset V, I ⊆ S ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
        (S.card : ℝ) * g ((∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) / (S.card : ℝ)) ≤ (I.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hS0 : S.card = 0
    · refine ⟨∅, empty_subset S, by simp, ?_⟩
      simp [hS0]
    · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
      have hSne : S.Nonempty := card_pos.mp hSpos
      let deg : V → ℕ := fun v => (S.filter (G.Adj v)).card
      let Sv : V → Finset V := fun v => S.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
      have hSv_lt : ∀ v ∈ S, (Sv v).card < n := by
        intro v hv
        rw [← hScard]
        apply card_lt_card
        rw [ssubset_iff_subset_ne]
        refine ⟨filter_subset _ S, ?_⟩
        intro heq
        have : v ∈ Sv v := by rw [heq]; exact hv
        simp [Sv] at this
      -- Apply IH to each Sv v
      have hIH : ∀ v ∈ S, ∃ I : Finset V, I ⊆ Sv v ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
          ((Sv v).card : ℝ) *
            g ((∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) / ((Sv v).card : ℝ)) ≤ (I.card : ℝ) := by
        intro v hv
        exact ih (Sv v).card (hSv_lt v hv) (Sv v) rfl
      choose Iv hIv_sub hIv_ind hIv_bound using hIH
      -- Pick v0 in S maximizing (Iv v).card
      obtain ⟨v0, hv0S, hv0max⟩ := exists_max_image S (fun v => if hv : v ∈ S then (Iv v hv).card else 0) hSne
      let I0 : Finset V := insert v0 (Iv v0 hv0S)
      have hv0_not_mem : v0 ∉ Iv v0 hv0S := by
        intro hmem
        have := hIv_sub v0 hv0S hmem
        simp [Sv] at this
      have hI0_sub : I0 ⊆ S := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hv0S
        · exact filter_subset _ S (hIv_sub v0 hv0S hx')
      have hI0_ind : ∀ a ∈ I0, ∀ b ∈ I0, ¬ G.Adj a b := by
        intro a ha b hb
        rcases mem_insert.mp ha with ha0 | ha' <;> rcases mem_insert.mp hb with hb0 | hb'
        · rw [ha0, hb0]; exact G.loopless.irrefl v0
        · rw [ha0]; exact ((mem_filter.mp (hIv_sub v0 hv0S hb')).2).2
        · rw [hb0]; intro hadj
          exact ((mem_filter.mp (hIv_sub v0 hv0S ha')).2).2 ((G.adj_comm _ _).mp hadj)
        · exact hIv_ind v0 hv0S a ha' b hb'
      have hI0_card : I0.card = (Iv v0 hv0S).card + 1 := card_insert_of_notMem hv0_not_mem
      refine ⟨I0, hI0_sub, hI0_ind, ?_⟩
      -- Set up real quantities N and d
      set N : ℝ := (S.card : ℝ) with hN_def
      have hN_pos : 0 < N := by rw [hN_def]; exact_mod_cast hSpos
      set E : ℝ := ∑ v ∈ S, (deg v : ℝ) with hE_def
      set d : ℝ := E / N with hd_def
      have hE_nonneg : 0 ≤ E := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hd_nonneg : 0 ≤ d := div_nonneg hE_nonneg (le_of_lt hN_pos)
      -- Partition identity: (Sv v).card + deg v + 1 = S.card
      have hpart : ∀ v ∈ S, (Sv v).card + deg v + 1 = S.card := by
        intro v hv
        have hdisj1 : Disjoint (Sv v) (S.filter (G.Adj v)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact ((mem_filter.mp hx1).2).2 (mem_filter.mp hx2).2
        have hdisj2 : Disjoint (Sv v ∪ S.filter (G.Adj v)) {v} := by
          rw [disjoint_singleton_right, mem_union]
          rintro (h1 | h2)
          · exact ((mem_filter.mp h1).2).1 rfl
          · exact G.loopless.irrefl v (mem_filter.mp h2).2
        have hunion : (Sv v ∪ S.filter (G.Adj v)) ∪ {v} = S := by
          ext x
          simp only [mem_union, mem_filter, mem_singleton, Sv]
          constructor
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
            · exact hx
            · exact hx
            · exact hv
          · intro hx
            by_cases hxv : x = v
            · exact Or.inr hxv
            · by_cases hadj : G.Adj v x
              · exact Or.inl (Or.inr ⟨hx, hadj⟩)
              · exact Or.inl (Or.inl ⟨hx, hxv, hadj⟩)
        have hcard := congr_arg Finset.card hunion
        rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_singleton] at hcard
        exact hcard
      -- Edge removal identity for triangle-free graphs
      have hedge : ∀ v ∈ S,
          (∑ w ∈ Sv v, ((Sv v).filter (G.Adj w)).card) + 2 * (∑ u ∈ S.filter (G.Adj v), deg u)
            = ∑ x ∈ S, deg x := by
        intro v hv
        -- Express sums as cardinalities of ordered adjacent pairs in S x S
        let P : Finset (V × V) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
        let Pv : Finset (V × V) := (Sv v ×ˢ Sv v).filter (fun p => G.Adj p.1 p.2)
        let A : Finset (V × V) := ((S.filter (G.Adj v)) ×ˢ S).filter (fun p => G.Adj p.1 p.2)
        let B : Finset (V × V) := (S ×ˢ (S.filter (G.Adj v))).filter (fun p => G.Adj p.1 p.2)
        have hP_card : P.card = ∑ x ∈ S, deg x := by
          rw [card_filter]
          rw [sum_product]
          apply sum_congr rfl
          intro x _
          rw [← card_filter]
        have hPv_card : Pv.card = ∑ w ∈ Sv v, ((Sv v).filter (G.Adj w)).card := by
          rw [card_filter, sum_product]
          apply sum_congr rfl
          intro w _
          rw [← card_filter]
        have hA_card : A.card = ∑ u ∈ S.filter (G.Adj v), deg u := by
          rw [card_filter, sum_product]
          apply sum_congr rfl
          intro u _
          rw [← card_filter]
        have hB_card : B.card = ∑ u ∈ S.filter (G.Adj v), deg u := by
          rw [card_filter, sum_product_right]
          apply sum_congr rfl
          intro u _
          rw [← card_filter]
          congr 1
          ext x
          simp [G.adj_comm]
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          simp only [A, B, mem_filter, mem_product] at h1 h2
          have hvx : G.Adj v x := h1.1.1.2
          have hvy : G.Adj v y := h2.1.2.2
          have hxy : G.Adj x y := h1.2
          have hclique : G.IsNClique 3 {v, x, y} := by
            refine ⟨?_, ?_⟩
            · intro a ha b hb hab
              simp only [mem_coe, mem_insert, mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact absurd rfl hab
              · exact hvx
              · exact hvy
              · exact (G.adj_comm _ _).mp hvx
              · exact absurd rfl hab
              · exact hxy
              · exact (G.adj_comm _ _).mp hvy
              · exact (G.adj_comm _ _).mp hxy
              · exact absurd rfl hab
            · have hne1 : v ≠ x := G.ne_of_adj hvx
              have hne2 : v ≠ y := G.ne_of_adj hvy
              have hne3 : x ≠ y := G.ne_of_adj hxy
              rw [card_insert_of_notMem (by simp [hne1, hne2]),
                  card_insert_of_notMem (by simp [hne3]), card_singleton]
          exact htf {v, x, y} hclique
        have hPvAB_disj : Disjoint Pv (A ∪ B) := by
          rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          simp only [Pv, A, B, mem_union, mem_filter, mem_product, Sv] at h1 h2
          rcases h2 with hA | hB
          · exact h1.1.1.2.2 hA.1.1.2
          · exact h1.1.2.2.2 hB.1.2.2
        have hunion : Pv ∪ (A ∪ B) = P := by
          ext ⟨x, y⟩
          simp only [Pv, A, B, P, mem_union, mem_filter, mem_product, Sv]
          constructor
          · rintro (⟨⟨⟨hx, _⟩, ⟨hy, _⟩⟩, hxy⟩ | (⟨⟨⟨hx, _⟩, hy⟩, hxy⟩ | ⟨⟨hx, ⟨hy, _⟩⟩, hxy⟩))
            · exact ⟨⟨hx, hy⟩, hxy⟩
            · exact ⟨⟨hx, hy⟩, hxy⟩
            · exact ⟨⟨hx, hy⟩, hxy⟩
          · rintro ⟨⟨hx, hy⟩, hxy⟩
            by_cases hxv : G.Adj v x
            · exact Or.inr (Or.inl ⟨⟨⟨hx, hxv⟩, hy⟩, hxy⟩)
            · by_cases hyv : G.Adj v y
              · exact Or.inr (Or.inr ⟨⟨hx, ⟨hy, hyv⟩⟩, hxy⟩)
              · refine Or.inl ⟨⟨⟨hx, ?_, hxv⟩, ⟨hy, ?_, hyv⟩⟩, hxy⟩
                · rintro rfl; exact hyv hxy
                · rintro rfl; exact hxv ((G.adj_comm _ _).mp hxy)
        have hcard := congr_arg Finset.card hunion
        rw [card_union_of_disjoint hPvAB_disj, card_union_of_disjoint hAB_disj,
            hPv_card, hA_card, hB_card, hP_card] at hcard
        linarith
      -- Double sum of neighbor degrees equals sum of squared degrees
      have hdeg_sq : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (deg u : ℝ)) = ∑ u ∈ S, (deg u : ℝ) ^ 2 := by
        have h1 : ∀ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (deg u : ℝ) =
            ∑ u ∈ S, if G.Adj v u then (deg u : ℝ) else 0 := by
          intro v _
          rw [Finset.sum_filter]
        rw [sum_congr rfl h1, sum_comm]
        apply sum_congr rfl
        intro u _
        have h2 : ∑ v ∈ S, (if G.Adj v u then (deg u : ℝ) else 0) =
            ∑ v ∈ S.filter (G.Adj u), (deg u : ℝ) := by
          rw [Finset.sum_filter]
          apply sum_congr rfl
          intro v _
          simp [G.adj_comm]
        rw [h2, sum_const, nsmul_eq_mul]
        ring
      -- Cauchy-Schwarz: E^2 <= N * sum (deg u)^2
      have hcs : E ^ 2 ≤ N * ∑ u ∈ S, (deg u : ℝ) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (deg u : ℝ))
        simpa [E, N] using this
      -- Convexity lower bound for each v in S
      have hstep : ∀ v ∈ S,
          1 + ((Sv v).card : ℝ) * g d +
            ((∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) - ((Sv v).card : ℝ) * d) * g' d
            ≤ (I0.card : ℝ) := by
        intro v hv
        have hmax : (Iv v hv).card ≤ (Iv v0 hv0S).card := by
          have := hv0max v hv
          simpa [hv, hv0S] using this
        have hI_le : 1 + ((Iv v hv).card : ℝ) ≤ (I0.card : ℝ) := by
          rw [hI0_card]
          exact_mod_cast (by omega : 1 + (Iv v hv).card ≤ (Iv v0 hv0S).card + 1)
        have hbound := hIv_bound v hv
        by_cases hSv0 : (Sv v).card = 0
        · have hSv_empty : Sv v = ∅ := card_eq_zero.mp hSv0
          simp only [hSv_empty, card_empty, Nat.cast_zero, sum_empty, zero_mul, sub_zero, add_zero]
          have : (0 : ℝ) ≤ (Iv v hv).card := Nat.cast_nonneg _
          linarith
        · have hSv_pos : (0 : ℝ) < ((Sv v).card : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hSv0
          set Ev : ℝ := ∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)
          set dv : ℝ := Ev / ((Sv v).card : ℝ)
          have hdv_nonneg : 0 ≤ dv := div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (le_of_lt hSv_pos)
          have hconv := g_convex_ineq hd_nonneg hdv_nonneg
          have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hSv_pos)
          have hsimp : ((Sv v).card : ℝ) * (g d + (dv - d) * g' d) =
              ((Sv v).card : ℝ) * g d + (Ev - ((Sv v).card : ℝ) * d) * g' d := by
            have hdv_eq : ((Sv v).card : ℝ) * dv = Ev := mul_div_cancel₀ Ev (ne_of_gt hSv_pos)
            calc ((Sv v).card : ℝ) * (g d + (dv - d) * g' d)
                = ((Sv v).card : ℝ) * g d + (((Sv v).card : ℝ) * dv - ((Sv v).card : ℝ) * d) * g' d := by ring
              _ = ((Sv v).card : ℝ) * g d + (Ev - ((Sv v).card : ℝ) * d) * g' d := by rw [hdv_eq]
          linarith
      -- Sum hstep over all v in S
      have hsum_le : ∑ v ∈ S,
          (1 + ((Sv v).card : ℝ) * g d +
            ((∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) - ((Sv v).card : ℝ) * d) * g' d)
          ≤ N * (I0.card : ℝ) := by
        calc _ ≤ ∑ _v ∈ S, (I0.card : ℝ) := sum_le_sum hstep
          _ = N * (I0.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      -- Compute sum of (Sv v).card
      have hsum_Nv : ∑ v ∈ S, ((Sv v).card : ℝ) = N ^ 2 - E - N := by
        have h1 : ∀ v ∈ S, ((Sv v).card : ℝ) = N - (deg v : ℝ) - 1 := by
          intro v hv
          have := hpart v hv
          have hcast : ((Sv v).card : ℝ) + (deg v : ℝ) + 1 = N := by rw [hN_def]; exact_mod_cast this
          linarith
        rw [sum_congr rfl h1]
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, E, N]
        ring
      -- Compute sum of Ev
      have hsum_Ev : ∑ v ∈ S, ∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ) =
          N * E - 2 * ∑ u ∈ S, (deg u : ℝ) ^ 2 := by
        have h1 : ∀ v ∈ S, (∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) =
            E - 2 * ∑ u ∈ S.filter (G.Adj v), (deg u : ℝ) := by
          intro v hv
          have := hedge v hv
          have hcast : (∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) +
              2 * ∑ u ∈ S.filter (G.Adj v), (deg u : ℝ) = E := by
            rw [hE_def]; exact_mod_cast this
          linarith
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hdeg_sq]
      -- Combine algebraically
      have hLHS : ∑ v ∈ S,
          (1 + ((Sv v).card : ℝ) * g d +
            ((∑ w ∈ Sv v, (((Sv v).filter (G.Adj w)).card : ℝ)) - ((Sv v).card : ℝ) * d) * g' d) =
          N + (N ^ 2 - E - N) * g d +
            (N * E - 2 * ∑ u ∈ S, (deg u : ℝ) ^ 2 - (N ^ 2 - E - N) * d) * g' d := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_sub_distrib,
          hsum_Nv, hsum_Ev]
        ring
      rw [hLHS] at hsum_le
      have hE_eq : E = N * d := (mul_div_cancel₀ E (ne_of_gt hN_pos)).symm
      have hcs' : N * d ^ 2 ≤ ∑ u ∈ S, (deg u : ℝ) ^ 2 := by
        rw [hE_eq] at hcs
        nlinarith
      have hg'_neg : g' d ≤ 0 := g'_nonpos hd_nonneg
      have hterm : N * (d - d ^ 2) * g' d ≤
          (N * E - 2 * ∑ u ∈ S, (deg u : ℝ) ^ 2 - (N ^ 2 - E - N) * d) * g' d := by
        have hcoeff : N * E - 2 * ∑ u ∈ S, (deg u : ℝ) ^ 2 - (N ^ 2 - E - N) * d ≤ N * (d - d ^ 2) := by
          rw [hE_eq]
          nlinarith
        exact mul_le_mul_of_nonpos_right hcoeff hg'_neg
      have hdiff := shearer_diff_ineq hd_nonneg
      have hfinal : N * (N * g d) ≤ N * (I0.card : ℝ) := by
        rw [hE_eq] at hsum_le
        nlinarith
      exact le_of_mul_le_mul_left hfinal hN_pos

private lemma exp_400_lt_pow : Real.exp 400 < (3 : ℝ) ^ 400 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 400 = Real.exp 1 ^ 400 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  exact pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)

theorem prove_H1 : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3.H1 := by
  rw [OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3.H1]
  rw [Filter.eventually_atTop]
  refine ⟨3 ^ 400, fun n hn C htf hdeg => ?_⟩
  have hn_pos : 1 ≤ n := le_trans (one_le_pow₀ (by norm_num)) hn
  have h2n : 1 ≤ 2 * n - 1 := by omega
  obtain ⟨I, _, hI_ind, hI_bound⟩ := shearer_indep C htf (2 * n - 1) Finset.univ (by simp)
  -- Upper bound on average degree d <= sqrt(12 * n)
  set N : ℝ := ((2 * n - 1 : ℕ) : ℝ) with hN_def
  have hN_pos : 0 < N := by rw [hN_def]; exact_mod_cast (show 0 < 2 * n - 1 by omega)
  set s : ℝ := Real.sqrt (12 * (n : ℝ)) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 12 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hdeg_le : ∀ v : Fin (2 * n - 1), (((Finset.univ.filter (C.Adj v)).card : ℕ) : ℝ) ≤ s := by
    intro v
    have hncard : (Finset.univ.filter (C.Adj v)).card = (C.neighborSet v).ncard := by
      have hset : ((Finset.univ.filter (C.Adj v) : Finset (Fin (2 * n - 1))) : Set (Fin (2 * n - 1)))
          = C.neighborSet v := by
        ext x; simp [SimpleGraph.mem_neighborSet]
      rw [← hset, Set.ncard_coe_finset]
    have hsq : ((Finset.univ.filter (C.Adj v)).card : ℕ) ^ 2 < 12 * n := by
      rw [hncard]; exact hdeg v
    have hsqR : (((Finset.univ.filter (C.Adj v)).card : ℕ) : ℝ) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]
      exact_mod_cast le_of_lt hsq
    nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter (C.Adj v)).card]
  have hd_le : (∑ v ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
      (((Finset.univ.filter (C.Adj v)).card : ℕ) : ℝ)) / N ≤ s := by
    rw [div_le_iff₀ hN_pos]
    calc ∑ v ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
            (((Finset.univ.filter (C.Adj v)).card : ℕ) : ℝ)
        ≤ ∑ _v ∈ (Finset.univ : Finset (Fin (2 * n - 1))), s := sum_le_sum (fun v _ => hdeg_le v)
      _ = N * s := by simp [N]
      _ = s * N := mul_comm _ _
  have hd_nonneg : 0 ≤ (∑ v ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
      (((Finset.univ.filter (C.Adj v)).card : ℕ) : ℝ)) / N :=
    div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (le_of_lt hN_pos)
  have hI_ge_g : N * g s ≤ (I.card : ℝ) := by
    have hanti := g_anti hd_nonneg hd_le
    have hcard_univ : ((Finset.univ : Finset (Fin (2 * n - 1))).card : ℝ) = N := by simp [N]
    rw [hcard_univ] at hI_bound
    exact le_trans (mul_le_mul_of_nonneg_left hanti (le_of_lt hN_pos)) hI_bound
  -- Lower bound g s for n >= 3^400
  have hn_real : (3 : ℝ) ^ 400 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_s : (200 : ℝ) ≤ Real.log s := by
    have h1 : Real.exp 400 < 12 * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc Real.exp 400 < (3 : ℝ) ^ 400 := exp_400_lt_pow
        _ ≤ (n : ℝ) := hn_real
        _ ≤ 12 * (n : ℝ) := by linarith only [hn0]
    have h2 : (400 : ℝ) < Real.log (12 * (n : ℝ)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      exact h1
    have h3 : Real.log (12 * (n : ℝ)) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    linarith
  have hs_ge_1000 : (1000 : ℝ) ≤ s := by
    have h3_10 : (1000000 : ℝ) ≤ (3 : ℝ) ^ 400 := by
      have h1 : (1000000 : ℝ) ≤ (3 : ℝ) ^ 14 := by norm_num
      have h2 : (3 : ℝ) ^ 14 ≤ (3 : ℝ) ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact le_trans h1 h2
    have hn1000 : (1000000 : ℝ) ≤ (n : ℝ) := le_trans h3_10 hn_real
    have hsq1 : (1000 : ℝ) ^ 2 ≤ s ^ 2 := by
      have h1k : (1000 : ℝ) ^ 2 = 1000000 := by norm_num
      rw [h1k, hs_sq]
      linarith only [hn1000]
    exact le_of_sq_le_sq hsq1 (le_of_lt hs_pos)
  have hN_ge : (n : ℝ) ≤ N := by
    rw [hN_def]
    exact_mod_cast (show n ≤ 2 * n - 1 by omega)
  have hI_ge_2s : 2 * s ≤ (I.card : ℝ) := by
    have hlog_s8 : (200 : ℝ) ≤ Real.log (s + 8) :=
      le_trans hlog_s (Real.log_le_log hs_pos (by linarith only []))
    have hden : 4 * (s + 8) ≤ 8 * s := by linarith only [hs_ge_1000]
    have hgs : (200 : ℝ) / (8 * s) ≤ g s := by
      unfold g
      exact div_le_div₀ (le_trans (by norm_num) hlog_s8) hlog_s8 (by positivity) hden
    have hmul : N * ((200 : ℝ) / (8 * s)) ≤ (I.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hgs (le_of_lt hN_pos)) hI_ge_g
    have hns : 2 * s ≤ N * ((200 : ℝ) / (8 * s)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have h16 : 2 * s * (8 * s) = 16 * s ^ 2 := by ring
      rw [h16, hs_sq]
      linarith only [hN_ge, hs_ge_1000, hs_sq]
    linarith
  -- Choose k = Nat.sqrt (12 * n) + 1 <= I.card
  set k : ℕ := Nat.sqrt (12 * n) + 1 with hk_def
  have hk_le_real : (k : ℝ) ≤ s + 1 := by
    have hsq : (Nat.sqrt (12 * n) : ℝ) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq, sq]
      exact_mod_cast Nat.sqrt_le (12 * n)
    have hle : (Nat.sqrt (12 * n) : ℝ) ≤ s := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (12 * n))]
    rw [hk_def]
    push_cast
    linarith
  have hk_le_I : k ≤ I.card := by
    have : (k : ℝ) ≤ (I.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hk_le_I
  refine ⟨Q, fun b hb c hc => hI_ind b (hQ_sub hb) c (hQ_sub hc), ?_, ?_⟩
  · rw [hQ_card, hk_def, sq]
    exact le_of_lt (Nat.lt_succ_sqrt (12 * n))
  · rw [hQ_card]
    have h120 : (120 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
      have h1 : (120 : ℝ) * (s + 1) ≤ (n : ℝ) := by
        -- s >= 1000 and s^2 = 12*n, so n = s^2 / 12 >= 1000*s/12 > 83*s, wait: need s >= 1500!
        have hs_ge_2000 : (2000 : ℝ) ≤ s := by
          have h3_14 : (4000000 : ℝ) ≤ (3 : ℝ) ^ 400 := by
            have h1' : (4000000 : ℝ) ≤ (3 : ℝ) ^ 16 := by norm_num
            have h2' : (3 : ℝ) ^ 16 ≤ (3 : ℝ) ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            exact le_trans h1' h2'
          have hn2000 : (4000000 : ℝ) ≤ (n : ℝ) := le_trans h3_14 hn_real
          have hsq2 : (2000 : ℝ) ^ 2 ≤ s ^ 2 := by
            have h2k : (2000 : ℝ) ^ 2 = 4000000 := by norm_num
            rw [h2k, hs_sq]
            linarith only [hn2000]
          exact le_of_sq_le_sq hsq2 (le_of_lt hs_pos)
        have hmul : (2000 : ℝ) * s ≤ 12 * (n : ℝ) := by
          rw [← hs_sq, sq]
          exact mul_le_mul_of_nonneg_right hs_ge_2000 (le_of_lt hs_pos)
        have h12 : 12 * (120 * (s + 1)) ≤ 2000 * s := by linarith only [hs_ge_2000]
        linarith only [h12, hmul]
      linarith
    exact_mod_cast h120

end ShearerBound

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R3.H1 :=
  ShearerBound.prove_H1
