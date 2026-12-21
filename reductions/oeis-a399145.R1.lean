import OMAStatements.S_oeis_a399145

/-!
# Reduction R1 for OEIS A399145: disjoint union decomposition via `noTriple 1`

Unconditionally proves that:
1. `crossingSet 1 N` is the finite union over `(m, k) ∈ orderPairs N` of the pairwise
   crossing sets `C(m, k) = {p : ℂ | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}`.
2. Any two distinct pairs `(m₁, k₁) ≠ (m₂, k₂)` in `orderPairs N` yield at least three
   distinct polygon orders `3 ≤ a < b < c`, so `noTriple 1` implies the pairwise crossing
   sets are pairwise disjoint.
3. Hence `OMA.S_oeis_a399145.main` reduces to `H1` (`noTriple 1`) and `H2` (exact
   finiteness and cardinality `2 * (m - m.gcd k)` for each pair `3 ≤ m < k`).
-/

namespace OMA.R_oeis_a399145_R1

open OMA.S_oeis_a399145

private lemma triple_of_distinct_pairs {m₁ k₁ m₂ k₂ : ℕ}
    (hm₁ : 3 ≤ m₁) (h₁ : m₁ < k₁) (hm₂ : 3 ≤ m₂) (h₂ : m₂ < k₂)
    (hne : (m₁, k₁) ≠ (m₂, k₂)) :
    ∃ a b c : ℕ, 3 ≤ a ∧ a < b ∧ b < c ∧
      (a = m₁ ∨ a = k₁ ∨ a = m₂ ∨ a = k₂) ∧
      (b = m₁ ∨ b = k₁ ∨ b = m₂ ∨ b = k₂) ∧
      (c = m₁ ∨ c = k₁ ∨ c = m₂ ∨ c = k₂) := by
  by_cases hm : m₁ = m₂
  · subst hm
    have hk : k₁ ≠ k₂ := fun h => hne (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact ⟨m₁, k₁, k₂, hm₁, h₁, hlt, by tauto, by tauto, by tauto⟩
    · exact ⟨m₁, k₂, k₁, hm₁, h₂, hgt, by tauto, by tauto, by tauto⟩
  · rcases lt_or_gt_of_ne hm with hlt | hgt
    · by_cases hkm : k₁ = m₂
      · exact ⟨m₁, k₁, k₂, hm₁, h₁, by omega, by tauto, by tauto, by tauto⟩
      · rcases lt_or_gt_of_ne hkm with hk | hk
        · exact ⟨m₁, k₁, m₂, hm₁, h₁, hk, by tauto, by tauto, by tauto⟩
        · exact ⟨m₁, m₂, k₁, hm₁, hlt, hk, by tauto, by tauto, by tauto⟩
    · by_cases hkm : k₂ = m₁
      · exact ⟨m₂, k₂, k₁, hm₂, h₂, by omega, by tauto, by tauto, by tauto⟩
      · rcases lt_or_gt_of_ne hkm with hk | hk
        · exact ⟨m₂, k₂, m₁, hm₂, h₂, hk, by tauto, by tauto, by tauto⟩
        · exact ⟨m₂, m₁, k₂, hm₂, hgt, hk, by tauto, by tauto, by tauto⟩

private lemma crossingSet_eq_biUnion (N : ℕ) :
    crossingSet 1 N =
      ⋃ mk ∈ orderPairs N,
        {p : ℂ | ∃ i j, i < mk.1 ∧ j < mk.2 ∧ side 1 mk.1 i p ∧ side 1 mk.2 j p} := by
  ext p
  simp only [crossingSet, orderPairs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨m, k, i, j, hm, hmk, hkN, hi, hj, hsm, hsk⟩
    exact ⟨m, k, ⟨⟨by omega, by omega⟩, hm, hmk⟩, i, j, hi, hj, hsm, hsk⟩
  · rintro ⟨m, k, ⟨⟨_, hkN⟩, hm, hmk⟩, i, j, hi, hj, hsm, hsk⟩
    exact ⟨m, k, i, j, hm, hmk, by omega, hi, hj, hsm, hsk⟩

private lemma pair_crossing_disjoint (h1 : noTriple 1) {N : ℕ}
    {mk₁ mk₂ : ℕ × ℕ} (hmk₁ : mk₁ ∈ orderPairs N) (hmk₂ : mk₂ ∈ orderPairs N)
    (hne : mk₁ ≠ mk₂) :
    Disjoint
      {p : ℂ | ∃ i j, i < mk₁.1 ∧ j < mk₁.2 ∧ side 1 mk₁.1 i p ∧ side 1 mk₁.2 j p}
      {p : ℂ | ∃ i j, i < mk₂.1 ∧ j < mk₂.2 ∧ side 1 mk₂.1 i p ∧ side 1 mk₂.2 j p} := by
  simp only [orderPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmk₁ hmk₂
  rw [Set.disjoint_left]
  rintro p ⟨i₁, j₁, hi₁, hj₁, hs_m₁, hs_k₁⟩ ⟨i₂, j₂, hi₂, hj₂, hs_m₂, hs_k₂⟩
  obtain ⟨a, b, c, ha, hab, hbc, ha_mem, hb_mem, hc_mem⟩ :=
    triple_of_distinct_pairs hmk₁.2.1 hmk₁.2.2 hmk₂.2.1 hmk₂.2.2 hne
  have witness : ∀ x : ℕ, (x = mk₁.1 ∨ x = mk₁.2 ∨ x = mk₂.1 ∨ x = mk₂.2) →
      ∃ idx, idx < x ∧ side 1 x idx p := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨i₁, hi₁, hs_m₁⟩
    · exact ⟨j₁, hj₁, hs_k₁⟩
    · exact ⟨i₂, hi₂, hs_m₂⟩
    · exact ⟨j₂, hj₂, hs_k₂⟩
  obtain ⟨ia, hia, hsa⟩ := witness a ha_mem
  obtain ⟨ib, hib, hsb⟩ := witness b hb_mem
  obtain ⟨ic, hic, hsc⟩ := witness c hc_mem
  exact h1 a b c ia ib ic ha hab hbc hia hib hic p hsa hsb hsc

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_s : (s : Set α).PairwiseDisjoint f :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hfin_s : ∀ x ∈ s, (f x).Finite := fun x hx => hfin x (Finset.mem_insert_of_mem hx)
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_u : (⋃ x ∈ s, f x).Finite := s.finite_toSet.biUnion fun x hx => hfin_s x hx
    have hda : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion₂_right]
      intro x hx
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) (fun h => ha (h ▸ hx))
    rw [Set.ncard_union_eq hda hfin_a hfin_u, ih hdisj_s hfin_s]

/-- `H1`: No three sides from distinct regular polygons meet at a proper crossing. -/
def H1 : Prop := noTriple 1

/-- `H2`: Exact count of proper crossings between any two distinct polygons `P_m`, `P_k` (`3 ≤ m < k`). -/
def H2 : Prop :=
  ∀ m k : ℕ, 3 ≤ m → m < k →
    ({p : ℂ | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}).Finite ∧
    ({p : ℂ | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}).ncard =
      2 * (m - m.gcd k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399145.main := by
  intro h1 h2
  refine ⟨h1, fun N _hN => ?_⟩
  rw [crossingSet_eq_biUnion]
  have hdisj : (orderPairs N : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun mk => {p : ℂ | ∃ i j, i < mk.1 ∧ j < mk.2 ∧ side 1 mk.1 i p ∧ side 1 mk.2 j p}) := by
    intro mk₁ hmk₁ mk₂ hmk₂ hne
    exact pair_crossing_disjoint h1 hmk₁ hmk₂ hne
  have hfin : ∀ mk ∈ orderPairs N,
      ({p : ℂ | ∃ i j, i < mk.1 ∧ j < mk.2 ∧ side 1 mk.1 i p ∧ side 1 mk.2 j p}).Finite := by
    intro mk hmk
    simp only [orderPairs, Finset.mem_filter] at hmk
    exact (h2 mk.1 mk.2 hmk.2.1 hmk.2.2).1
  rw [ncard_biUnion_finset (orderPairs N) _ hdisj hfin]
  have hsum :
      ∑ mk ∈ orderPairs N,
        ({p : ℂ | ∃ i j, i < mk.1 ∧ j < mk.2 ∧ side 1 mk.1 i p ∧ side 1 mk.2 j p}).ncard =
      ∑ mk ∈ orderPairs N, 2 * (mk.1 - mk.1.gcd mk.2) := by
    refine Finset.sum_congr rfl fun mk hmk => ?_
    simp only [orderPairs, Finset.mem_filter] at hmk
    exact (h2 mk.1 mk.2 hmk.2.1 hmk.2.2).2
  rw [hsum, ← Finset.mul_sum]

end OMA.R_oeis_a399145_R1
