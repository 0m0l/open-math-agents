import OMAReductions.R_Erdos288_erdos_288_variants_exists_k_gt_2_R1

namespace OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R1_H2_R1

open OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R1

/-- Relative prime gaps, as in the parent. -/
def H1 : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ B : ℕ+, N ≤ B →
    ∃ p : ℕ+, (p : ℕ).Prime ∧ p ≤ B ∧ (B : ℚ) < (1 + ε) * p

/-- Local obstruction for three blocks. Only consider a long block of positive
mass far below a light top scale. Test just the multiples of a single prime
greater than three, with no integrality assumption on the family. -/
def H2 : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ C L : ℕ, 0 < C ∧
    ∀ (I : Fin 3 → ℕ+ × ℕ+) (B : ℕ+),
    (∀ i, (I i).1 ≤ (I i).2) → (∀ i, (I i).2 ≤ B) →
    (∃ j, (I j).2 = B) →
    (∀ i, (B : ℕ) ≤ C * ((I i).2 : ℕ) →
      (∑ d ∈ Finset.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) < ε) →
    ∀ i, C * ((I i).2 : ℕ) < (B : ℕ) →
    L < (Finset.Icc (I i).1 (I i).2).card →
    ε ≤ (∑ d ∈ Finset.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) →
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧
      p ∣ (∑ j, ∑ d ∈ (Finset.Icc (I j).1 (I j).2).filter
        (fun d : ℕ+ => p ∣ (d : ℕ)), (d⁻¹ : ℚ)).den

lemma local_free (I : Fin 3 → ℕ+ × ℕ+) (n : ℕ+)
    (hn : (∑ j, ∑ d ∈ Set.Icc (I j).1 (I j).2, (d⁻¹ : ℚ)) = n)
    (p : ℕ) (hp : p.Prime) :
    ¬ p ∣ (∑ j, ∑ d ∈ (Finset.Icc (I j).1 (I j).2).filter
        (fun d : ℕ+ => p ∣ (d : ℕ)), (d⁻¹ : ℚ)).den := by
  let r := ∑ j, ∑ d ∈ (Finset.Icc (I j).1 (I j).2).filter
    (fun d : ℕ+ => ¬ p ∣ (d : ℕ)), (d⁻¹ : ℚ)
  have hr : ¬ p ∣ r.den := by
    apply prime_free_sum hp
    intro j _
    apply prime_free_sum hp
    intro d hd h
    rw [Rat.den_inv_of_ne_zero (by exact_mod_cast d.ne_zero)] at h
    exact (Finset.mem_filter.mp hd).2 (by simpa using h)
  have eq : (∑ j, ∑ d ∈ (Finset.Icc (I j).1 (I j).2).filter
      (fun d : ℕ+ => p ∣ (d : ℕ)), (d⁻¹ : ℚ)) = ((n : ℕ) : ℚ) - r := by
    rw [eq_sub_iff_add_eq]
    unfold r
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_filter_add_sum_filter_not]
    simpa only [Set.toFinset_Icc] using hn
  rw [eq, Rat.natCast_sub_den]
  exact hr

/-- Induct on the number of blocks still above a length cutoff. The gap
argument is adapted from the parent's finite_fixed_scales. -/
lemma bound (primes : H1) (obs : H2) (m L : ℕ) :
    ∃ U : ℕ, ∀ (I : Fin 3 → ℕ+ × ℕ+),
    (∀ i, (I i).1 ≤ (I i).2) →
    (∃ n : ℕ+, (∑ j, ∑ d ∈ Set.Icc (I j).1 (I j).2, (d⁻¹ : ℚ)) = n) →
    (Finset.univ.filter fun i => L < (Finset.Icc (I i).1 (I i).2).card).card ≤ m →
    ∀ i, (Finset.Icc (I i).1 (I i).2).card ≤ U := by
  classical
  induction m generalizing L with
  | zero =>
    refine ⟨L, ?_⟩
    intro I _ _ hc i
    by_contra! h
    exact (Nat.not_lt_of_ge hc) (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  | succ m ih =>
    let k := 3
    obtain ⟨δ, hδ, gap⟩ := bounded_unit_fraction_gap (k * L)
    let ε := δ / (k + 1 : ℚ)
    have he : 0 < ε := div_pos hδ (by positivity)
    have hed : ε * (k + 1 : ℚ) = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨C, A, hC, test⟩ := obs ε he
    obtain ⟨T, light⟩ := light_comparable_block primes k C ε he
    obtain ⟨U, recBound⟩ := ih (max L A)
    refine ⟨max (max U L) T, ?_⟩
    intro I ordered hn hc j
    by_contra! hj
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (fun i => (I i).2)
      ⟨j, Finset.mem_univ _⟩
    let B := (I b).2
    have top (i : Fin 3) : (I i).2 ≤ B := hb i (Finset.mem_univ _)
    have hB : T < (B : ℕ) := by
      apply lt_of_lt_of_le ((le_max_right (max U L) T).trans_lt hj)
      calc
        _ ≤ (Finset.Icc 1 (B : ℕ)).card := by
          apply Finset.card_le_card_of_injOn (fun d : ℕ+ => (d : ℕ))
          · intro d hd
            exact Finset.mem_Icc.mpr ⟨d.property, (Finset.mem_Icc.mp hd).2.trans (top j)⟩
          · intro x _ y _ h
            exact Subtype.ext h
        _ = _ := by simp
    have thin := light I B hB top hn
    obtain ⟨n, hn⟩ := hn
    let block (i : Fin k) := Finset.Icc (I i).1 (I i).2
    let weight (i : Fin k) := ∑ d ∈ block i, (d⁻¹ : ℚ)
    let low := Finset.univ.filter fun i => (block i).card ≤ L
    let high := Finset.univ.filter fun i => L < (block i).card
    have hsplit : (∑ i ∈ low, weight i) + (∑ i ∈ high, weight i) = n := by
      rw [show (∑ i ∈ low, weight i) + (∑ i ∈ high, weight i) = ∑ i, weight i by
        simpa only [low, high, not_le] using Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (block i).card ≤ L) weight]
      simpa only [Set.toFinset_Icc, weight, block] using hn
    have hcard (i) (hi : i ∈ low) : (block i).card ≤ L := by
      exact (Finset.mem_filter.mp hi).2
    have hjhigh : j ∈ high := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((le_max_right U L).trans (le_max_left _ T)).trans_lt hj⟩
    let terms := low.sigma block
    have lc : Fintype.card terms ≤ k * L := by
      rw [Fintype.card_coe, Finset.card_sigma]
      have hc : low.card ≤ k := by simpa using Finset.card_le_card (Finset.subset_univ low)
      exact (low.sum_le_card_nsmul (fun i => (block i).card) L hcard).trans (Nat.mul_le_mul_right _ hc)
    have hl : (∑ x : terms, ((x.val.2 : ℕ) : ℚ)⁻¹) = ∑ i ∈ low, weight i := by
      rw [Finset.sum_coe_sort terms (fun x => ((x.2 : ℕ) : ℚ)⁻¹)]
      exact Finset.sum_sigma ..
    have hpos : 0 < ∑ i ∈ high, weight i := by
      apply Finset.sum_pos _ ⟨_, hjhigh⟩
      intro i _
      exact Finset.sum_pos (fun d _ => inv_pos.mpr (by exact_mod_cast d.property))
        ⟨_, Finset.mem_Icc.mpr ⟨le_rfl, ordered i⟩⟩
    have lb := gap terms lc (n : ℕ) (fun x => x.val.2)
    rw [hl] at lb
    have hd := lb (by linarith)
    have small (i) (hi : i ∈ high) : weight i ≤ ε := by
      by_contra! hw
      have ha : (block i).card ≤ A := by
        by_contra! h
        have far : C * ((I i).2 : ℕ) < (B : ℕ) := lt_of_not_ge fun h' =>
          (thin i h').not_ge hw.le
        obtain ⟨p, hp, _, bad⟩ := test I B ordered top ⟨b, rfl⟩ thin i far h hw.le
        exact local_free I n hn p hp bad
      have sub : (Finset.univ.filter fun t => max L A < (block t).card) ⊂ high := by
        refine ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (le_max_left L A).trans_lt (Finset.mem_filter.mp ht).2⟩, ?_⟩
        intro h
        exact (Finset.mem_filter.mp (h hi)).2.not_ge (ha.trans (le_max_right ..))
      have hlt := Finset.card_lt_card sub
      have hle : high.card ≤ m + 1 := hc
      have hu := recBound I ordered ⟨n, hn⟩ (Nat.le_of_lt_succ (hlt.trans_le hle)) j
      exact hj.not_ge (hu.trans ((le_max_left U L).trans (le_max_left ..)))
    have ub : (∑ i ∈ high, weight i) ≤ (k : ℚ) * ε := by
      have hc : high.card ≤ k := by simpa using Finset.card_le_card (Finset.subset_univ high)
      calc
        _ ≤ (high.card : ℚ) * ε := by simpa only [nsmul_eq_mul] using high.sum_le_card_nsmul weight ε small
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R1.H2 := by
  intro primes obs
  obtain ⟨U, hu⟩ := bound primes obs 3 0
  refine ⟨3, by decide, 1, U, by decide, ?_⟩
  intro I ho hn i j hi
  exact False.elim (hi.not_ge (hu I ho hn (by
    exact (Finset.card_le_univ _).trans (by simp)) i))

end OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R1_H2_R1
