import OMAStatements.S_mo_132786

-- Problem: Testing contrasts in statistics: Is this provably a hard problem, or not?
-- Upstream: formal-conjectures statements/mo-132786.lean:0 (declaration OMA.S_mo_132786.main)
-- Credit: @queelius (Alexander Richard Towell)

namespace OMA_mo_132786

open OMA.S_mo_132786 MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

private local instance instProbStandardErrors (n : ℕ) : IsProbabilityMeasure (standardErrors n) := by
  unfold standardErrors
  infer_instance

/-! ### Part 1: Combinatorics of crossingSlopes, intervalSamples, rank, and candidates -/

private lemma card_crossingSlopes_le {n : ℕ} (x y : Fin n → ℝ) :
    (crossingSlopes x y).card ≤ n * (n - 1) / 2 := by
  classical
  unfold crossingSlopes
  refine (Finset.card_image_le).trans ?_
  have hsub : (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ x ij.1 ≠ x ij.2) ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 := by
    intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    exact hij.1
  refine (Finset.card_le_card hsub).trans ?_
  -- Bijection with powersetCard 2 (Finset.univ : Finset (Fin n))
  let f : Fin n × Fin n → Finset (Fin n) := fun ij => {ij.1, ij.2}
  have hmaps : Set.MapsTo f
      (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 : Finset (Fin n × Fin n))
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))) := by
    intro ij hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, f]
    exact Finset.card_pair hij.ne
  have hinj : Set.InjOn f
      (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 : Finset (Fin n × Fin n)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [f] at hpq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    have hq1 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := hpq.symm ▸ Finset.mem_insert_self q.1 {q.2}
    have hq2 : q.2 ∈ ({p.1, p.2} : Finset (Fin n)) := hpq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hp.ne
    · exact Prod.ext h1 h2
    · exact absurd (lt_trans (h1 ▸ hp) (h2 ▸ hq)) (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) hp.ne
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right] at hle
  exact hle

private lemma card_intervalSamples_le (c : Finset ℝ) :
    (intervalSamples c).card ≤ c.card + 1 := by
  classical
  unfold intervalSamples
  split_ifs with h
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  · simp

private lemma intervalSamples_nonempty (c : Finset ℝ) :
    (intervalSamples c).Nonempty := by
  classical
  unfold intervalSamples
  split_ifs with h
  · exact Finset.insert_nonempty _ _
  · exact Finset.singleton_nonempty 0

private lemma card_candidates_le {n : ℕ} (x y : Fin n → ℝ) :
    (candidates x y).card ≤ (n * (n - 1) / 2 + 1) * (n - 1) := by
  classical
  unfold candidates
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ s ∈ intervalSamples (crossingSlopes x y),
        ((Finset.Icc 1 (n - 1)).image fun k => Finset.univ.filter fun i => rank x y s i < k).card
        ≤ ∑ _s ∈ intervalSamples (crossingSlopes x y), (n - 1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          refine Finset.card_image_le.trans ?_
          rw [Nat.card_Icc]
          omega
    _ = (intervalSamples (crossingSlopes x y)).card * (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n * (n - 1) / 2 + 1) * (n - 1) := by
          refine Nat.mul_le_mul_right (n - 1) ?_
          exact (card_intervalSamples_le _).trans (Nat.add_le_add_right (card_crossingSlopes_le x y) 1)

private def prec {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (j i : Fin n) : Prop :=
  y j - s * x j < y i - s * x i ∨ (y j - s * x j = y i - s * x i ∧ j < i)

private lemma prec_irrefl {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    ¬ prec x y s i i := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

private lemma prec_trans {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) {i j k : Fin n}
    (hij : prec x y s i j) (hjk : prec x y s j k) : prec x y s i k := by
  rcases hij with h1 | ⟨h1e, h1i⟩ <;> rcases hjk with h2 | ⟨h2e, h2i⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2e ▸ h1)
  · exact Or.inl (h1e.symm ▸ h2)
  · exact Or.inr ⟨h1e.trans h2e, lt_trans h1i h2i⟩

private lemma prec_total {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) {i j : Fin n} (hne : i ≠ j) :
    prec x y s i j ∨ prec x y s j i := by
  rcases lt_trichotomy (y i - s * x i) (y j - s * x j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
  · exact Or.inr (Or.inl h)

private lemma rank_lt_of_prec {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) {i j : Fin n}
    (h : prec x y s i j) : rank x y s i < rank x y s j := by
  classical
  unfold rank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, and_false, or_self, not_false_eq_true]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact prec_trans x y s hk h

private lemma rank_injective {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) :
    Function.Injective (rank x y s) := by
  intro i j hij
  by_contra hne
  rcases prec_total x y s hne with h | h
  · exact absurd hij (rank_lt_of_prec x y s h).ne
  · exact absurd hij.symm (rank_lt_of_prec x y s h).ne

private lemma rank_lt_n {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    rank x y s i < n := by
  classical
  unfold rank
  have hss : (Finset.univ.filter fun j : Fin n =>
      y j - s * x j < y i - s * x i ∨ (y j - s * x j = y i - s * x i ∧ j < i)) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, and_false, or_self, not_false_eq_true]
  simpa [Finset.card_fin] using Finset.card_lt_card hss

private lemma rank_surj {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) {r : ℕ} (hr : r < n) :
    ∃ i : Fin n, rank x y s i = r := by
  classical
  have hsub : Finset.univ.image (rank x y s) ⊆ Finset.range n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (rank_lt_n x y s i)
  have hcard : (Finset.range n).card ≤ (Finset.univ.image (rank x y s)).card := by
    rw [Finset.card_image_of_injective _ (rank_injective x y s), Finset.card_fin, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : r ∈ Finset.univ.image (rank x y s) := heq.symm ▸ Finset.mem_range.mpr hr
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private lemma candidates_proper {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    ∀ S ∈ candidates x y, S.Nonempty ∧ S ≠ Finset.univ := by
  classical
  intro S hS
  unfold candidates at hS
  rcases Finset.mem_biUnion.mp hS with ⟨s, _, hSk⟩
  rcases Finset.mem_image.mp hSk with ⟨k, hk, rfl⟩
  simp only [Finset.mem_Icc] at hk
  constructor
  · obtain ⟨i0, hi0⟩ := rank_surj x y s (by omega : 0 < n)
    refine ⟨i0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi0]
    omega
  · obtain ⟨im, him⟩ := rank_surj x y s (by omega : n - 1 < n)
    intro huniv
    have hmem : im ∈ Finset.univ.filter fun i => rank x y s i < k := by
      rw [huniv]; exact Finset.mem_univ im
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, him] at hmem
    omega

private lemma candidates_nonempty {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    (candidates x y).Nonempty := by
  classical
  obtain ⟨s, hs⟩ := intervalSamples_nonempty (crossingSlopes x y)
  refine ⟨Finset.univ.filter fun i => rank x y s i < 1, ?_⟩
  unfold candidates
  refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨1, ?_, rfl⟩⟩
  simp only [Finset.mem_Icc]
  omega

private lemma exists_sample_preserving_order {n : ℕ} (x y : Fin n → ℝ) (s : ℝ) :
    ∃ s0 ∈ intervalSamples (crossingSlopes x y),
      ∀ i j : Fin n, y i - s * x i < y j - s * x j → y i - s0 * x i < y j - s0 * x j := by
  classical
  set c := crossingSlopes x y
  have hcross : ∀ i j : Fin n, x i ≠ x j → (y i - y j) / (x i - x j) ∈ c := by
    intro i j hxne
    rcases lt_or_gt_of_ne (fun h : i = j => hxne (congrArg x h)) with hij | hji
    · exact Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hxne⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨(j, i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hxne.symm⟩, ?_⟩
      have h1 : x j - x i = -(x i - x j) := by ring
      have h2 : y j - y i = -(y i - y j) := by ring
      rw [h1, h2, neg_div_neg_eq]
  have hsame_side : ∀ (s0 : ℝ),
      (∀ t ∈ c, t ≠ s → (t < s ∧ t < s0) ∨ (s < t ∧ s0 < t)) →
      ∀ i j : Fin n, y i - s * x i < y j - s * x j → y i - s0 * x i < y j - s0 * x j := by
    intro s0 hside i j hij
    by_cases hxeq : x i = x j
    · rw [hxeq] at hij ⊢; linarith
    · set t := (y i - y j) / (x i - x j)
      have ht_mem : t ∈ c := hcross i j hxeq
      have hdiff : ∀ u : ℝ, (y j - u * x j) - (y i - u * x i) = (u - t) * (x i - x j) := by
        intro u
        have hne : x i - x j ≠ 0 := sub_ne_zero.mpr hxeq
        dsimp only [t]
        field_simp [hne]
        ring
      have hpos_s : 0 < (s - t) * (x i - x j) := by rw [← hdiff s]; linarith
      have ht_ne : t ≠ s := by
        intro h; rw [h, sub_self, zero_mul] at hpos_s; exact lt_irrefl 0 hpos_s
      have hgoal : 0 < (s0 - t) * (x i - x j) := by
        rcases hside t ht_mem ht_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hxpos : 0 < x i - x j := pos_of_mul_pos_right hpos_s (by linarith)
          exact mul_pos (by linarith) hxpos
        · have hxneg : x i - x j < 0 := by
            by_contra hge; push Not at hge
            have := mul_nonpos_of_nonpos_of_nonneg (show s - t ≤ 0 by linarith) hge
            linarith
          exact mul_pos_of_neg_of_neg (by linarith) hxneg
      rw [← hdiff s0] at hgoal
      linarith
  by_cases hc : c.Nonempty
  · set cle := c.filter fun a => a ≤ s
    by_cases hcle : cle.Nonempty
    · let a := cle.max' hcle
      have ha_mem_cle : a ∈ cle := cle.max'_mem hcle
      have ha_c : a ∈ c := (Finset.mem_filter.mp ha_mem_cle).1
      have ha_le : a ≤ s := (Finset.mem_filter.mp ha_mem_cle).2
      let larger := c.filter fun b => a < b
      let s0 := if h' : larger.Nonempty then (a + larger.min' h') / 2 else a + 1
      have hs0_mem : s0 ∈ intervalSamples c := by
        unfold intervalSamples
        rw [dif_pos hc]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha_c, rfl⟩)
      refine ⟨s0, hs0_mem, hsame_side s0 fun t ht htne => ?_⟩
      by_cases hta : t ≤ a
      · left
        refine ⟨lt_of_le_of_ne (hta.trans ha_le) htne, ?_⟩
        dsimp only [s0]
        split_ifs with h'
        · have hlt : a < larger.min' h' := (Finset.mem_filter.mp (larger.min'_mem h')).2
          linarith
        · linarith
      · push Not at hta
        have ht_larger : t ∈ larger := Finset.mem_filter.mpr ⟨ht, hta⟩
        have hlarger : larger.Nonempty := ⟨t, ht_larger⟩
        have hmin_le : larger.min' hlarger ≤ t := larger.min'_le t ht_larger
        have hs_lt_t : s < t := by
          by_contra hle; push Not at hle
          have ht_cle : t ∈ cle := Finset.mem_filter.mpr ⟨ht, hle⟩
          have := cle.le_max' t ht_cle
          linarith
        have hs_lt_min : s < larger.min' hlarger := by
          have hm_mem := Finset.mem_filter.mp (larger.min'_mem hlarger)
          by_contra hle; push Not at hle
          have hm_cle : larger.min' hlarger ∈ cle := Finset.mem_filter.mpr ⟨hm_mem.1, hle⟩
          have := cle.le_max' _ hm_cle
          linarith [hm_mem.2]
        right
        refine ⟨hs_lt_t, ?_⟩
        dsimp only [s0]
        rw [dif_pos hlarger]
        linarith
    · -- All elements of c are strictly greater than s
      let s0 := c.min' hc - 1
      have hs0_mem : s0 ∈ intervalSamples c := by
        unfold intervalSamples
        rw [dif_pos hc]
        exact Finset.mem_insert_self _ _
      refine ⟨s0, hs0_mem, hsame_side s0 fun t ht _ => ?_⟩
      have hmin_le : c.min' hc ≤ t := c.min'_le t ht
      have hs_lt : s < t := by
        by_contra hle; push Not at hle
        exact hcle ⟨t, Finset.mem_filter.mpr ⟨ht, hle⟩⟩
      exact Or.inr ⟨hs_lt, by dsimp only [s0]; linarith⟩
  · -- c is empty, so x is constant
    have hs0_mem : (0 : ℝ) ∈ intervalSamples c := by
      unfold intervalSamples
      rw [dif_neg hc]
      exact Finset.mem_singleton_self 0
    refine ⟨0, hs0_mem, hsame_side 0 fun t ht _ => False.elim (hc ⟨t, ht⟩)⟩

private lemma exists_candidate_le_loss {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ)
    (T : Finset (Fin n)) (s' a' b' : ℝ) :
    ∃ S ∈ candidates x y, ∃ s a b : ℝ, loss x y S s a b ≤ loss x y T s' a' b' := by
  classical
  -- First reduce to a' <= b' by swapping T with Tᶜ if b' < a'
  have hmain : ∀ (U : Finset (Fin n)) (α β : ℝ), α ≤ β →
      ∃ S ∈ candidates x y, ∃ s a b : ℝ, loss x y S s a b ≤ loss x y U s' α β := by
    intro U α β hαβ
    obtain ⟨S₀, hS₀⟩ := candidates_nonempty hn x y
    by_cases heq : α = β
    · subst heq
      refine ⟨S₀, hS₀, s', α, α, ?_⟩
      simp [loss]
    · have hlt : α < β := lt_of_le_of_ne hαβ heq
      let m := (α + β) / 2
      let L := Finset.univ.filter fun i : Fin n => y i - s' * x i < m
      have hsq_le_left : ∀ r : ℝ, r < m → (r - α) ^ 2 ≤ (r - β) ^ 2 := by
        intro r hr
        have : (r - β) ^ 2 - (r - α) ^ 2 = (β - α) * (α + β - 2 * r) := by ring
        have hpos : 0 ≤ (β - α) * (α + β - 2 * r) := mul_nonneg (by linarith) (by dsimp [m] at hr; linarith)
        linarith
      have hsq_le_right : ∀ r : ℝ, m ≤ r → (r - β) ^ 2 ≤ (r - α) ^ 2 := by
        intro r hr
        have : (r - α) ^ 2 - (r - β) ^ 2 = (β - α) * (2 * r - (α + β)) := by ring
        have hpos : 0 ≤ (β - α) * (2 * r - (α + β)) := mul_nonneg (by linarith) (by dsimp [m] at hr; linarith)
        linarith
      by_cases hL0 : L = ∅
      · refine ⟨S₀, hS₀, s', β, β, ?_⟩
        unfold loss
        refine Finset.sum_le_sum fun i _ => ?_
        have hge : m ≤ y i - s' * x i := by
          by_contra hlt_i; push Not at hlt_i
          have : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_i⟩
          rw [hL0] at this; exact Finset.notMem_empty i this
        simp only [ite_self]
        split_ifs
        · simpa [sub_add_eq_sub_sub] using hsq_le_right (y i - s' * x i) hge
        · exact le_refl _
      · by_cases hLu : L = Finset.univ
        · refine ⟨S₀, hS₀, s', α, α, ?_⟩
          unfold loss
          refine Finset.sum_le_sum fun i _ => ?_
          have hlt_i : y i - s' * x i < m := by
            have : i ∈ L := hLu ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp this).2
          simp only [ite_self]
          split_ifs
          · exact le_refl _
          · simpa [sub_add_eq_sub_sub] using hsq_le_left (y i - s' * x i) hlt_i
        · -- 1 <= L.card <= n - 1, so L itself is in candidates x y!
          have hL_pos : 0 < L.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL0)
          have hL_lt : L.card < n := by
            have hss : L ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hLu
            simpa [Finset.card_fin] using Finset.card_lt_card hss
          obtain ⟨s0, hs0_mem, hs0_ord⟩ := exists_sample_preserving_order x y s'
          let S := Finset.univ.filter fun i : Fin n => rank x y s0 i < L.card
          have hS_cand : S ∈ candidates x y := by
            unfold candidates
            refine Finset.mem_biUnion.mpr ⟨s0, hs0_mem, Finset.mem_image.mpr ⟨L.card, ?_, rfl⟩⟩
            simp only [Finset.mem_Icc]; omega
          have hSL : S = L := by
            -- First show every i ∈ L has rank s0 i < L.card (since all j ∉ L have strictly larger rank)
            have hL_sub_S : L ⊆ S := by
              intro i hi
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hhi : y i - s' * x i < m := (Finset.mem_filter.mp hi).2
              -- Every j with prec s0 j i must lie in L
              have hprec_sub : (Finset.univ.filter fun j : Fin n =>
                  y j - s0 * x j < y i - s0 * x i ∨
                  (y j - s0 * x j = y i - s0 * x i ∧ j < i)) ⊆ L.erase i := by
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hne : j ≠ i := fun h => prec_irrefl x y s0 i (h ▸ hj)
                refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
                by_contra hge; push Not at hge
                have hlt_s0 : y i - s0 * x i < y j - s0 * x j := hs0_ord i j (lt_of_lt_of_le hhi hge)
                rcases hj with h1 | ⟨h1, _⟩ <;> linarith
              have hcard := Finset.card_le_card hprec_sub
              rw [Finset.card_erase_of_mem hi] at hcard
              unfold rank
              omega
            have hS_card : S.card = L.card := by
              have himg : S.image (rank x y s0) = Finset.range L.card := by
                ext r
                simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hr
                  obtain ⟨i, hi⟩ := rank_surj x y s0 (lt_trans hr hL_lt)
                  exact ⟨i, hi ▸ hr, hi⟩
              rw [← Finset.card_image_of_injective S (rank_injective x y s0), himg, Finset.card_range]
            exact (Finset.eq_of_subset_of_card_le hL_sub_S (le_of_eq hS_card)).symm
          refine ⟨S, hS_cand, s', α, β, ?_⟩
          rw [hSL]
          unfold loss
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hiL : i ∈ L
          · have hlt_i : y i - s' * x i < m := (Finset.mem_filter.mp hiL).2
            simp only [hiL, ↓reduceIte]
            split_ifs
            · exact le_refl _
            · simpa [sub_add_eq_sub_sub] using hsq_le_left (y i - s' * x i) hlt_i
          · have hge_i : m ≤ y i - s' * x i := by
              by_contra hlt_i; push Not at hlt_i
              exact hiL (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt_i⟩)
            simp only [hiL, ↓reduceIte]
            split_ifs
            · simpa [sub_add_eq_sub_sub] using hsq_le_right (y i - s' * x i) hge_i
            · exact le_refl _
  rcases le_total a' b' with hab | hba
  · exact hmain T a' b' hab
  · have hswap : loss x y T s' a' b' = loss x y Tᶜ s' b' a' := by
      unfold loss
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T <;> simp [hi]
    rw [hswap]
    exact hmain Tᶜ b' a' hba

/-! ### Part 2: Exact attainment, continuity, measurability, and invariance via orthogonal projection -/

private noncomputable def toE {n : ℕ} : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

private lemma norm_sq_toE {n : ℕ} (v : Fin n → ℝ) :
    ‖toE v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private noncomputable def nullSubspace {n : ℕ} (x : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {toE x, toE (fun _ => 1)}

private noncomputable def altSubspace {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {toE x, toE (fun i => if i ∈ S then 1 else 0), toE (fun i => if i ∈ S then 0 else 1)}

private lemma mem_nullSubspace_iff {n : ℕ} (x : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ nullSubspace x ↔ ∃ s a : ℝ, v = toE (fun i => s * x i + a) := by
  unfold nullSubspace
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨s, a, rfl⟩
    refine ⟨s, a, ?_⟩
    ext i
    simp [toE]
  · rintro ⟨s, a, rfl⟩
    refine ⟨s, a, ?_⟩
    ext i
    simp [toE]

private lemma mem_altSubspace_iff {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ altSubspace x S ↔ ∃ s a b : ℝ, v = toE (fun i => s * x i + if i ∈ S then a else b) := by
  unfold altSubspace
  rw [Submodule.mem_span_insert]
  simp_rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨s, z, ⟨a, b, rfl⟩, rfl⟩
    refine ⟨s, a, b, ?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [toE, hi]
  · rintro ⟨s, a, b, rfl⟩
    refine ⟨s, a • toE (fun i => if i ∈ S then 1 else 0) + b • toE (fun i => if i ∈ S then 0 else 1),
      ⟨a, b, rfl⟩, ?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [toE, hi]

private lemma proj_sq_le_sq {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ V) :
    ‖w - V.starProjection w‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
  set u : EuclideanSpace ℝ (Fin n) := V.starProjection w
  have hwu : w - u ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have huv : u - v ∈ V := V.sub_mem (Submodule.starProjection_apply_mem V w) hv
  have horth : @inner ℝ _ _ (w - u) (u - v) = 0 := by
    rw [real_inner_comm]
    exact hwu (u - v) huv
  have hsplit : w - v = (w - u) + (u - v) := by abel
  rw [hsplit, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖u - v‖]

private lemma loss_eq_norm_sq {n : ℕ} (x y : Fin n → ℝ) (S : Finset (Fin n)) (s a b : ℝ) :
    loss x y S s a b = ‖toE y - toE (fun i => s * x i + if i ∈ S then a else b)‖ ^ 2 := by
  rw [← map_sub, norm_sq_toE]
  rfl

private lemma nullRSS_eq_proj_sq {n : ℕ} (x y : Fin n → ℝ) :
    nullRSS x y = ‖toE y - (nullSubspace x).starProjection (toE y)‖ ^ 2 := by
  set d := ‖toE y - (nullSubspace x).starProjection (toE y)‖ ^ 2
  have hd_mem : d ∈ {v | ∃ s a : ℝ, v = loss x y ∅ s a a} := by
    obtain ⟨s, a, hsa⟩ := (mem_nullSubspace_iff x _).mp (Submodule.starProjection_apply_mem (nullSubspace x) (toE y))
    refine ⟨s, a, ?_⟩
    have hloss : loss x y ∅ s a a = ‖toE y - toE (fun i => s * x i + a)‖ ^ 2 := by
      simpa [loss_eq_norm_sq] using loss_eq_norm_sq x y ∅ s a a
    rw [hloss, ← hsa]
  have hd_le : ∀ v ∈ {v | ∃ s a : ℝ, v = loss x y ∅ s a a}, d ≤ v := by
    rintro v ⟨s, a, rfl⟩
    have hloss : loss x y ∅ s a a = ‖toE y - toE (fun i => s * x i + a)‖ ^ 2 := by
      simpa [loss_eq_norm_sq] using loss_eq_norm_sq x y ∅ s a a
    rw [hloss]
    exact proj_sq_le_sq (nullSubspace x) (toE y) _ ((mem_nullSubspace_iff x _).mpr ⟨s, a, rfl⟩)
  exact le_antisymm (csInf_le ⟨d, hd_le⟩ hd_mem) (le_csInf ⟨d, hd_mem⟩ hd_le)

private lemma exists_loss_attained_for_subset {n : ℕ} (x y : Fin n → ℝ) (S : Finset (Fin n)) :
    ∃ s a b : ℝ,
      loss x y S s a b = ‖toE y - (altSubspace x S).starProjection (toE y)‖ ^ 2 ∧
      ∀ s' a' b' : ℝ, loss x y S s a b ≤ loss x y S s' a' b' := by
  obtain ⟨s, a, b, hsab⟩ := (mem_altSubspace_iff x S _).mp (Submodule.starProjection_apply_mem (altSubspace x S) (toE y))
  refine ⟨s, a, b, ?_, fun s' a' b' => ?_⟩
  · rw [loss_eq_norm_sq, ← hsab]
  · rw [loss_eq_norm_sq, loss_eq_norm_sq, ← hsab]
    exact proj_sq_le_sq (altSubspace x S) (toE y) _ ((mem_altSubspace_iff x S _).mpr ⟨s', a', b', rfl⟩)

private noncomputable def properSubsets (n : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun T : Finset (Fin n) => T.Nonempty ∧ T ≠ Finset.univ

private lemma properSubsets_nonempty {n : ℕ} (hn : 2 ≤ n) : (properSubsets n).Nonempty := by
  classical
  refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, ?_⟩⟩
  intro h
  have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ Finset.mem_univ _
  simp only [Finset.mem_singleton, Fin.mk.injEq] at h1
  omega

private noncomputable def altProjSq {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (y : Fin n → ℝ) : ℝ :=
  ‖toE y - (altSubspace x S).starProjection (toE y)‖ ^ 2

private lemma alternativeRSS_attained_and_eq_min {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    (∃ S ∈ candidates x y, ∃ s a b : ℝ,
      alternativeRSS x y = loss x y S s a b ∧
      ∀ (T : Finset (Fin n)) (s' a' b' : ℝ), T.Nonempty → T ≠ Finset.univ →
        loss x y S s a b ≤ loss x y T s' a' b') ∧
    alternativeRSS x y = (properSubsets n).inf' (properSubsets_nonempty hn) (fun T => altProjSq x T y) := by
  classical
  obtain ⟨S_min, hS_cand, hS_le⟩ :=
    Finset.exists_min_image (candidates x y) (fun S => altProjSq x S y) (candidates_nonempty hn x y)
  obtain ⟨s, a, b, hloss_eq, hloss_min⟩ := exists_loss_attained_for_subset x y S_min
  have hopt_all : ∀ (T : Finset (Fin n)) (s' a' b' : ℝ), loss x y S_min s a b ≤ loss x y T s' a' b' := by
    intro T s' a' b'
    obtain ⟨S', hS'_cand, s'', a'', b'', hS'_le⟩ := exists_candidate_le_loss hn x y T s' a' b'
    obtain ⟨s0, a0, b0, h0_eq, h0_min⟩ := exists_loss_attained_for_subset x y S'
    calc
      loss x y S_min s a b = altProjSq x S_min y := hloss_eq
      _ ≤ altProjSq x S' y := hS_le S' hS'_cand
      _ = loss x y S' s0 a0 b0 := h0_eq.symm
      _ ≤ loss x y S' s'' a'' b'' := h0_min s'' a'' b''
      _ ≤ loss x y T s' a' b' := hS'_le
  have halt_eq : alternativeRSS x y = loss x y S_min s a b := by
    unfold alternativeRSS
    have hmem : loss x y S_min s a b ∈ {v | ∃ S ∈ candidates x y, ∃ s a b : ℝ, v = loss x y S s a b} :=
      ⟨S_min, hS_cand, s, a, b, rfl⟩
    have hlb : ∀ v ∈ {v | ∃ S ∈ candidates x y, ∃ s a b : ℝ, v = loss x y S s a b},
        loss x y S_min s a b ≤ v := by
      rintro v ⟨S', _, s', a', b', rfl⟩
      exact hopt_all S' s' a' b'
    exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  have hmin_eq : alternativeRSS x y = (properSubsets n).inf' (properSubsets_nonempty hn) (fun T => altProjSq x T y) := by
    rw [halt_eq, hloss_eq]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun T _ => ?_
      obtain ⟨sT, aT, bT, hTeq, _⟩ := exists_loss_attained_for_subset x y T
      unfold altProjSq
      rw [← hTeq, ← hloss_eq]
      exact hopt_all T sT aT bT
    · have hS_prop : S_min ∈ properSubsets n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, candidates_proper hn x y S_min hS_cand⟩
      exact Finset.inf'_le (fun T => altProjSq x T y) hS_prop
  exact ⟨⟨S_min, hS_cand, s, a, b, halt_eq, fun T s' a' b' _ _ => hopt_all T s' a' b'⟩, hmin_eq⟩

private lemma continuous_nullRSS {n : ℕ} (x : Fin n → ℝ) : Continuous (nullRSS x) := by
  have heq : nullRSS x = fun y => ‖toE y - (nullSubspace x).starProjection (toE y)‖ ^ 2 :=
    funext (nullRSS_eq_proj_sq x)
  rw [heq]
  have hsub : Continuous fun y : Fin n → ℝ => toE y - (nullSubspace x).starProjection (toE y) :=
    toE.continuous.sub ((nullSubspace x).starProjection.continuous.comp toE.continuous)
  exact (hsub.norm).pow 2

private lemma continuous_altProjSq {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) :
    Continuous (altProjSq x S) := by
  unfold altProjSq
  have hsub : Continuous fun y : Fin n → ℝ => toE y - (altSubspace x S).starProjection (toE y) :=
    toE.continuous.sub ((altSubspace x S).starProjection.continuous.comp toE.continuous)
  exact (hsub.norm).pow 2

private lemma continuous_alternativeRSS {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    Continuous (alternativeRSS x) := by
  have heq : alternativeRSS x = fun y =>
      (properSubsets n).inf' (properSubsets_nonempty hn) (fun T => altProjSq x T y) :=
    funext fun y => (alternativeRSS_attained_and_eq_min hn x y).2
  rw [heq]
  -- Finite inf' of continuous real functions is continuous
  have hcont_inf : ∀ (F : Finset (Finset (Fin n))) (hF : F.Nonempty),
      Continuous (fun y : Fin n → ℝ => F.inf' hF (fun T => altProjSq x T y)) := by
    intro F
    classical
    induction F using Finset.induction with
    | empty => intro hF; exact False.elim (Finset.not_nonempty_empty hF)
    | insert T F' hT ih =>
      intro _
      by_cases hF' : F'.Nonempty
      · have hstep : (fun y : Fin n → ℝ => (insert T F').inf' (Finset.insert_nonempty T F') (fun S => altProjSq x S y)) =
            fun y => min (altProjSq x T y) (F'.inf' hF' (fun S => altProjSq x S y)) := by
          ext y
          exact Finset.inf'_insert hF' _
        rw [hstep]
        exact (continuous_altProjSq x T).min (ih hF')
      · have hF'eq : F' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF'
        subst hF'eq
        simpa using continuous_altProjSq x T
  exact hcont_inf (properSubsets n) (properSubsets_nonempty hn)

private lemma measurable_gain {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    Measurable (gain x) := by
  unfold gain
  have hnull := (continuous_nullRSS x).measurable
  have halt := (continuous_alternativeRSS hn x).measurable
  have hset : MeasurableSet {y : Fin n → ℝ | nullRSS x y = 0} :=
    measurableSet_eq_fun hnull measurable_const
  exact Measurable.ite hset measurable_const (measurable_const.sub (halt.div hnull))

private lemma loss_affine_scale {n : ℕ} (x u : Fin n → ℝ) (S : Finset (Fin n))
    (a s σ : ℝ) (hσ : σ ≠ 0) (s' a' b' : ℝ) :
    loss x (fun i => a + s * x i + σ * u i) S s' a' b' =
      σ ^ 2 * loss x u S ((s' - s) / σ) ((a' - a) / σ) ((b' - a) / σ) := by
  unfold loss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · field_simp [hσ]; ring
  · field_simp [hσ]; ring

private lemma nullRSS_affine_scale {n : ℕ} (x u : Fin n → ℝ) (a s σ : ℝ) (hσ : 0 < σ) :
    nullRSS x (fun i => a + s * x i + σ * u i) = σ ^ 2 * nullRSS x u := by
  have hσne : σ ≠ 0 := hσ.ne'
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1 : nullRSS x (fun i => a + s * x i + σ * u i) ≤ σ ^ 2 * nullRSS x u := by
    obtain ⟨s0, a0, hs0a0⟩ := (mem_nullSubspace_iff x _).mp (Submodule.starProjection_apply_mem (nullSubspace x) (toE u))
    have hu_eq : nullRSS x u = loss x u ∅ s0 a0 a0 := by
      rw [nullRSS_eq_proj_sq, hs0a0]
      simpa [loss_eq_norm_sq] using (loss_eq_norm_sq x u ∅ s0 a0 a0).symm
    rw [hu_eq]
    have hmem : loss x (fun i => a + s * x i + σ * u i) ∅ (s + σ * s0) (a + σ * a0) (a + σ * a0) ∈
        {v | ∃ s' a' : ℝ, v = loss x (fun i => a + s * x i + σ * u i) ∅ s' a' a'} :=
      ⟨s + σ * s0, a + σ * a0, rfl⟩
    have hbdd : BddBelow {v | ∃ s' a' : ℝ, v = loss x (fun i => a + s * x i + σ * u i) ∅ s' a' a'} :=
      ⟨0, by rintro v ⟨s', a', rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
    have hle := csInf_le hbdd hmem
    rw [loss_affine_scale x u ∅ a s σ hσne] at hle
    have hs_eq : (s + σ * s0 - s) / σ = s0 := by field_simp [hσne]; ring
    have ha_eq : (a + σ * a0 - a) / σ = a0 := by field_simp [hσne]; ring
    rw [hs_eq, ha_eq] at hle
    exact hle
  have h2 : σ ^ 2 * nullRSS x u ≤ nullRSS x (fun i => a + s * x i + σ * u i) := by
    unfold nullRSS
    refine le_csInf ?_ ?_
    · exact ⟨_, 0, 0, rfl⟩
    · rintro v ⟨s', a', rfl⟩
      rw [loss_affine_scale x u ∅ a s σ hσne]
      refine mul_le_mul_of_nonneg_left ?_ hσ2.le
      have hbdd : BddBelow {v | ∃ s0 a0 : ℝ, v = loss x u ∅ s0 a0 a0} :=
        ⟨0, by rintro w ⟨s0, a0, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
      exact csInf_le hbdd ⟨(s' - s) / σ, (a' - a) / σ, rfl⟩
  exact le_antisymm h1 h2

private lemma alternativeRSS_affine_scale {n : ℕ} (hn : 2 ≤ n) (x u : Fin n → ℝ)
    (a s σ : ℝ) (hσ : 0 < σ) :
    alternativeRSS x (fun i => a + s * x i + σ * u i) = σ ^ 2 * alternativeRSS x u := by
  have hσne : σ ≠ 0 := hσ.ne'
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  obtain ⟨S1, hS1, s1, a1, b1, h1_eq, h1_min⟩ := (alternativeRSS_attained_and_eq_min hn x (fun i => a + s * x i + σ * u i)).1
  obtain ⟨S2, hS2, s2, a2, b2, h2_eq, h2_min⟩ := (alternativeRSS_attained_and_eq_min hn x u).1
  have hS1_prop := candidates_proper hn x _ S1 hS1
  have hS2_prop := candidates_proper hn x _ S2 hS2
  have hle1 : alternativeRSS x (fun i => a + s * x i + σ * u i) ≤ σ ^ 2 * alternativeRSS x u := by
    rw [h1_eq, h2_eq]
    calc
      loss x (fun i => a + s * x i + σ * u i) S1 s1 a1 b1
          ≤ loss x (fun i => a + s * x i + σ * u i) S2 (s + σ * s2) (a + σ * a2) (a + σ * b2) :=
            h1_min S2 _ _ _ hS2_prop.1 hS2_prop.2
      _ = σ ^ 2 * loss x u S2 s2 a2 b2 := by
            rw [loss_affine_scale x u S2 a s σ hσne]
            have hs_eq : (s + σ * s2 - s) / σ = s2 := by field_simp [hσne]; ring
            have ha_eq : (a + σ * a2 - a) / σ = a2 := by field_simp [hσne]; ring
            have hb_eq : (a + σ * b2 - a) / σ = b2 := by field_simp [hσne]; ring
            rw [hs_eq, ha_eq, hb_eq]
  have hle2 : σ ^ 2 * alternativeRSS x u ≤ alternativeRSS x (fun i => a + s * x i + σ * u i) := by
    rw [h1_eq, h2_eq, loss_affine_scale x u S1 a s σ hσne]
    exact mul_le_mul_of_nonneg_left (h2_min S1 _ _ _ hS1_prop.1 hS1_prop.2) hσ2.le
  exact le_antisymm hle1 hle2

private lemma gain_affine_scale {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (a s σ : ℝ) (hσ : 0 < σ) (u : Fin n → ℝ) :
    gain x (fun i => a + s * x i + σ * u i) = gain x u := by
  unfold gain
  rw [nullRSS_affine_scale x u a s σ hσ, alternativeRSS_affine_scale hn x u a s σ hσ]
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  by_cases h0 : nullRSS x u = 0
  · simp [h0]
  · have h0' : σ ^ 2 * nullRSS x u ≠ 0 := mul_ne_zero hσ2 h0
    simp only [h0, h0', ↓reduceIte]
    rw [mul_div_mul_left _ _ hσ2]

/-! ### Part 3: Upper-tail pValue calibration (with ties) -/

private lemma measure_upper_tail_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ENNReal) :
    MeasurableSet {t : ℝ | ν (Set.Ici t) ≤ α} ∧ ν {t : ℝ | ν (Set.Ici t) ≤ α} ≤ α := by
  set A : Set ℝ := {t : ℝ | ν (Set.Ici t) ≤ α}
  have hup : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ A → t₁ ≤ t₂ → t₂ ∈ A := fun t₁ t₂ h1 hle =>
    (measure_mono (Set.Ici_subset_Ici.mpr hle)).trans h1
  by_cases hne : A.Nonempty
  · by_cases hbdd : BddBelow A
    · set c := sInf A
      by_cases hc : c ∈ A
      · have hAeq : A = Set.Ici c := by
          ext t
          exact ⟨fun ht => csInf_le hbdd ht, fun ht => hup hc ht⟩
        rw [hAeq]
        exact ⟨measurableSet_Ici, hc⟩
      · have hAeq : A = Set.Ioi c := by
          ext t
          constructor
          · intro ht
            rcases lt_or_eq_of_le (csInf_le hbdd ht) with hlt | heq
            · exact hlt
            · exfalso
              have hct : c = t := heq
              rw [← hct] at ht
              exact hc ht
          · intro ht
            obtain ⟨a, haA, halt⟩ := exists_lt_of_csInf_lt hne ht
            exact hup haA halt.le
        rw [hAeq]
        refine ⟨measurableSet_Ioi, ?_⟩
        -- Approximate (c, infty) from below by [c + 1/(m+1), infty)
        have hseq : ∀ m : ℕ, c + 1 / ((m : ℝ) + 1) ∈ A := fun m => by
          rw [hAeq]
          change c < c + 1 / ((m : ℝ) + 1)
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        have hmono : Monotone (fun m : ℕ => Set.Ici (c + 1 / ((m : ℝ) + 1))) := by
          intro m₁ m₂ hm
          refine Set.Ici_subset_Ici.mpr ?_
          have h1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
          have h2 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
          have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := one_div_le_one_div_of_le h1 h2
          linarith
        have hunion : (⋃ m : ℕ, Set.Ici (c + 1 / ((m : ℝ) + 1))) = Set.Ioi c := by
          ext t
          simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_Ioi]
          constructor
          · rintro ⟨m, hm⟩
            have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
          · intro ht
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
            exact ⟨m, by linarith⟩
        rw [← hunion]
        have htend := tendsto_measure_iUnion_atTop (μ := ν) hmono
        exact le_of_tendsto htend (Eventually.of_forall fun m => hseq m)
    · -- A is not bounded below, hence A = Set.univ
      have hAeq : A = Set.univ := by
        ext t
        simp only [Set.mem_univ, iff_true]
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨a, haA, halt⟩ := hbdd t
        exact hup haA halt.le
      rw [hAeq]
      refine ⟨MeasurableSet.univ, ?_⟩
      have hmono : Monotone (fun m : ℕ => Set.Ici (-(m : ℝ))) := fun m₁ m₂ hm =>
        Set.Ici_subset_Ici.mpr (by have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm; linarith)
      have hunion : (⋃ m : ℕ, Set.Ici (-(m : ℝ))) = Set.univ := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
        obtain ⟨m, hm⟩ := exists_nat_gt (-t)
        exact ⟨m, by linarith⟩
      rw [← hunion]
      have htend := tendsto_measure_iUnion_atTop (μ := ν) hmono
      exact le_of_tendsto htend (Eventually.of_forall fun m => by
        have hmA : -(m : ℝ) ∈ A := hAeq ▸ Set.mem_univ _
        exact hmA)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨MeasurableSet.empty, by simp⟩

private lemma pValue_calibration {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (a s σ : ℝ) (hσ : 0 < σ) (α : ENNReal) :
    standardErrors n {u | pValue x (fun i => a + s * x i + σ * u i) ≤ α} ≤ α := by
  have hmeas : Measurable (gain x) := measurable_gain hn x
  have hinv : {u : Fin n → ℝ | pValue x (fun i => a + s * x i + σ * u i) ≤ α} =
      {u : Fin n → ℝ | pValue x u ≤ α} := by
    ext u
    simp only [Set.mem_setOf_eq, pValue, gain_affine_scale hn x a s σ hσ u]
  rw [hinv]
  set ν := (standardErrors n).map (gain x)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hp_eq : ∀ u : Fin n → ℝ, pValue x u = ν (Set.Ici (gain x u)) := fun u => by
    unfold pValue
    rw [Measure.map_apply hmeas measurableSet_Ici]
    rfl
  have hpre : {u : Fin n → ℝ | pValue x u ≤ α} = (gain x) ⁻¹' {t : ℝ | ν (Set.Ici t) ≤ α} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hp_eq]
  rw [hpre]
  obtain ⟨hAmeas, hAle⟩ := measure_upper_tail_le ν α
  rw [← Measure.map_apply hmeas hAmeas]
  exact hAle

/-! ### Part 4: Finite Monte Carlo calibration via exchangeability (with ties) -/

private lemma card_rank_le_bound {m : ℕ} (v : Fin m → ℝ) (α : ENNReal) :
    ((Finset.univ.filter fun j : Fin m =>
      ((Finset.univ.filter fun k : Fin m => v j ≤ v k).card : ENNReal) / (m : ENNReal) ≤ α).card : ENNReal)
      ≤ α * (m : ENNReal) := by
  classical
  set G := Finset.univ.filter fun j : Fin m =>
    ((Finset.univ.filter fun k : Fin m => v j ≤ v k).card : ENNReal) / (m : ENNReal) ≤ α
  by_cases hG : G.Nonempty
  · obtain ⟨j0, hj0G, hj0_min⟩ := Finset.exists_min_image G v hG
    have hsub : G ⊆ Finset.univ.filter fun k : Fin m => v j0 ≤ v k := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj0_min k hk⟩
    have hcard_le : (G.card : ENNReal) ≤ ((Finset.univ.filter fun k : Fin m => v j0 ≤ v k).card : ENNReal) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hj0_le : ((Finset.univ.filter fun k : Fin m => v j0 ≤ v k).card : ENNReal) / (m : ENNReal) ≤ α :=
      (Finset.mem_filter.mp hj0G).2
    have hm_pos : 0 < m := by
      have := Finset.card_pos.mpr hG
      exact lt_of_lt_of_le this ((Finset.card_le_univ G).trans_eq (Fintype.card_fin m))
    have hm_ne0 : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hm_netop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
    calc
      (G.card : ENNReal) ≤ ((Finset.univ.filter fun k : Fin m => v j0 ≤ v k).card : ENNReal) := hcard_le
      _ = (((Finset.univ.filter fun k : Fin m => v j0 ≤ v k).card : ENNReal) / (m : ENNReal)) * (m : ENNReal) := by
            rw [ENNReal.div_mul_cancel hm_ne0 hm_netop]
      _ ≤ α * (m : ENNReal) := mul_le_mul_of_nonneg_right hj0_le (bot_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
    simp

private lemma monteCarloP_calibration {n B : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (a s σ : ℝ) (hσ : 0 < σ) (α : ENNReal) :
    (Measure.pi (fun _ : Fin (B + 1) => standardErrors n)) {u |
      monteCarloP x (fun i => a + s * x i + σ * u 0 i) (fun k => u k.succ) ≤ α} ≤ α := by
  classical
  have hmeas : Measurable (gain x) := measurable_gain hn x
  set P : Measure (Fin (B + 1) → Fin n → ℝ) := Measure.pi (fun _ : Fin (B + 1) => standardErrors n)
  let R : Fin (B + 1) → (Fin (B + 1) → Fin n → ℝ) → ENNReal := fun j u =>
    ((Finset.univ.filter fun k : Fin (B + 1) => gain x (u j) ≤ gain x (u k)).card : ENNReal)
  let E : Fin (B + 1) → Set (Fin (B + 1) → Fin n → ℝ) := fun j =>
    {u | R j u / ((B + 1 : ℕ) : ENNReal) ≤ α}
  have hR_meas : ∀ j : Fin (B + 1), Measurable (R j) := by
    intro j
    have heq : R j = fun u => ∑ k : Fin (B + 1),
        if gain x (u j) ≤ gain x (u k) then (1 : ENNReal) else 0 := by
      ext u
      simp only [R, Finset.sum_boole]
    rw [heq]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact Measurable.ite
      (measurableSet_le (hmeas.comp (measurable_pi_apply j)) (hmeas.comp (measurable_pi_apply k)))
      measurable_const measurable_const
  have hE_meas : ∀ j : Fin (B + 1), MeasurableSet (E j) := fun j =>
    measurableSet_le ((hR_meas j).div_const _) measurable_const
  -- Show E 0 equals the target event
  have hE0_eq : {u : Fin (B + 1) → Fin n → ℝ |
      monteCarloP x (fun i => a + s * x i + σ * u 0 i) (fun k => u k.succ) ≤ α} = E 0 := by
    ext u
    simp only [Set.mem_setOf_eq, monteCarloP, gain_affine_scale hn x a s σ hσ (u 0), E, R]
    have hcard : (Finset.univ.filter fun k : Fin (B + 1) => gain x (u 0) ≤ gain x (u k)).card =
        1 + (Finset.univ.filter fun k : Fin B => gain x (u 0) ≤ gain x (u k.succ)).card := by
      have hsplit : (Finset.univ.filter fun k : Fin (B + 1) => gain x (u 0) ≤ gain x (u k)) =
          insert (0 : Fin (B + 1)) ((Finset.univ.filter fun k : Fin B =>
            gain x (u 0) ≤ gain x (u k.succ)).image Fin.succ) := by
        ext k
        cases k using Fin.cases with
        | zero => simp
        | succ k' => simp [Fin.succ_ne_zero]
      rw [hsplit, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.succ_injective _)]
      · ring
      · simp [Fin.succ_ne_zero]
    rw [hcard]
  rw [hE0_eq]
  -- Exchangeability: P (E j) = P (E 0) via swapping coordinates 0 and j
  have hExch : ∀ j : Fin (B + 1), P (E j) = P (E 0) := by
    intro j
    let σj : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 j
    let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (B + 1) => Fin n → ℝ) σj
    have hmp : MeasurePreserving φ P P :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (B + 1) => standardErrors n) σj
    have hpre : φ ⁻¹' (E 0) = E j := by
      ext u
      simp only [Set.mem_preimage, E, Set.mem_setOf_eq, R]
      have hφ_apply : ∀ k : Fin (B + 1), φ u k = u (σj k) := fun k => by
        have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin (B + 1) => Fin n → ℝ) σj u (σj k)
        simpa [φ, σj, MeasurableEquiv.coe_piCongrLeft, Equiv.swap_apply_self] using h1
      have hcard : (Finset.univ.filter fun k : Fin (B + 1) => gain x (φ u 0) ≤ gain x (φ u k)).card =
          (Finset.univ.filter fun k : Fin (B + 1) => gain x (u j) ≤ gain x (u k)).card := by
        simp_rw [hφ_apply, σj, Equiv.swap_apply_left]
        refine Finset.card_bij (fun k _ => Equiv.swap 0 j k) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk
        · intro k₁ _ k₂ _ h; exact (Equiv.swap 0 j).injective h
        · intro k hk
          refine ⟨Equiv.swap 0 j k, ?_, Equiv.swap_apply_self 0 j k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          simpa [Equiv.swap_apply_self] using hk
      rw [hcard]
    rw [← hpre, hmp.measure_preimage (hE_meas 0).nullMeasurableSet]
  -- Sum over j and apply deterministic pointwise bound
  have hsum_lhs : ((B + 1 : ℕ) : ENNReal) * P (E 0) =
      ∫⁻ u, (∑ j : Fin (B + 1), (E j).indicator (1 : (Fin (B + 1) → Fin n → ℝ) → ENNReal) u) ∂P := by
    have h1 : ((B + 1 : ℕ) : ENNReal) * P (E 0) = ∑ j : Fin (B + 1), P (E j) := by
      simp_rw [hExch, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h1, lintegral_finsetSum _ fun j _ => measurable_one.indicator (hE_meas j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_one (hE_meas j)]
  have hsum_le : ∫⁻ u, (∑ j : Fin (B + 1), (E j).indicator (1 : (Fin (B + 1) → Fin n → ℝ) → ENNReal) u) ∂P ≤
      α * ((B + 1 : ℕ) : ENNReal) := by
    calc
      ∫⁻ u, (∑ j : Fin (B + 1), (E j).indicator (1 : (Fin (B + 1) → Fin n → ℝ) → ENNReal) u) ∂P
          ≤ ∫⁻ _u, α * ((B + 1 : ℕ) : ENNReal) ∂P := by
            refine lintegral_mono fun u => ?_
            have hpt : (∑ j : Fin (B + 1), (E j).indicator (1 : (Fin (B + 1) → Fin n → ℝ) → ENNReal) u) =
                ((Finset.univ.filter fun j : Fin (B + 1) =>
                  ((Finset.univ.filter fun k : Fin (B + 1) => gain x (u j) ≤ gain x (u k)).card : ENNReal) /
                    ((B + 1 : ℕ) : ENNReal) ≤ α).card : ENNReal) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : u ∈ E j <;> simp [Set.indicator, E, R, hj]
            rw [hpt]
            exact card_rank_le_bound (fun j => gain x (u j)) α
      _ = α * ((B + 1 : ℕ) : ENNReal) := by
            rw [lintegral_const, measure_univ, mul_one]
  rw [← hsum_lhs, mul_comm] at hsum_le
  have hBne0 : ((B + 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B)
  have hBnetop : ((B + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (B + 1)
  calc
    P (E 0) = (P (E 0) * ((B + 1 : ℕ) : ENNReal)) / ((B + 1 : ℕ) : ENNReal) :=
      (ENNReal.mul_div_cancel_right hBne0 hBnetop).symm
    _ ≤ (α * ((B + 1 : ℕ) : ENNReal)) / ((B + 1 : ℕ) : ENNReal) :=
      ENNReal.div_le_div_right hsum_le _
    _ = α := ENNReal.mul_div_cancel_right hBne0 hBnetop

end OMA_mo_132786

theorem OMA.solution : type_of% @OMA.S_mo_132786.main := by
  intro n x hn
  refine ⟨fun y => ⟨OMA_mo_132786.card_candidates_le x y,
      OMA_mo_132786.candidates_proper hn x y,
      (OMA_mo_132786.alternativeRSS_attained_and_eq_min hn x y).1⟩,
    OMA_mo_132786.measurable_gain hn x,
    fun a s σ hσ u => OMA_mo_132786.gain_affine_scale hn x a s σ hσ u,
    fun a s σ hσ α _ => OMA_mo_132786.pValue_calibration hn x a s σ hσ α,
    fun B a s σ hσ α _ => OMA_mo_132786.monteCarloP_calibration hn x a s σ hσ α⟩
