import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2

-- Reduction Erdos40.erdos_40.variants.weaker.R2.H1.R2
-- Credit: @MMexicann

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R2

open AdditiveCombinatorics Filter Real Set
open OMA.R_Erdos40_erdos_40_variants_weaker_R2

/-!
# Distinct gaps inside equal blocks for the cap-four case of Erdős 40

For a width P, record a gap at most once in each block (iP,(i+1)P].
Zero is recorded in every nonempty block. Group the blocks into geometric
shells q^j ≤ i < q^(j+1). The finite energy estimate below shows that each
block contributes at least a sixteenth of the square of its population.
Consequently a square-root lower bound forces at least P/C incidences in
every shell for q and C fixed, independent of j and P.

The two remaining questions concern different kinds of repetition. Can the
incidences within shells be concentrated on gaps of very high multiplicity?
Can the unions of gaps in different shells have persistent large overlaps?
The order of quantifiers matters. Each shell index is fixed before the
width tends to infinity, and the overlap test uses one common width.
-/

-- A block has many distinct gaps, including zero. Only nonnegative
-- orientations are counted when estimating the second moment.
set_option maxHeartbeats 600000 in
lemma gap_count {A : Set ℕ} (hcap : ∀ n, sumRep A n ≤ 4)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ A) :
    S.card ^ 2 ≤ 16 * ((S ×ˢ S).image (fun p ↦ p.1 - p.2)).card := by
  classical
  let D := (S ×ˢ S).image (fun p ↦ p.1 - p.2)
  let T := (S ×ˢ S).filter (fun p ↦ p.2 ≤ p.1)
  let F := fun d : ℕ ↦ T.filter (fun p ↦ p.1 - p.2 = d)
  have ht : S.card ^ 2 ≤ 2 * T.card := by
    have hswap : ((S ×ˢ S).filter (fun p ↦ ¬ p.2 ≤ p.1)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
      intro p hp
      simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, le_of_not_ge hp.2⟩
    have hc := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (fun p ↦ p.2 ≤ p.1)
    rw [Finset.card_product, ← pow_two] at hc
    unfold T at hswap ⊢
    omega
  have hmass : ∑ d ∈ D, (F d).card = T.card := by
    have hall : ∀ p ∈ T, p.1 - p.2 ∈ D :=
      fun p hp ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    exact (Finset.sum_card_fiberwise_eq_card_filter T D (fun p ↦ p.1 - p.2)).trans
      (congrArg Finset.card (Finset.filter_true_of_mem hall))
  -- Equal gaps a-b = c-e give two representations of a+e = c+b.
  let R := fun p : ℕ × ℕ ↦ ({p} : Finset (ℕ × ℕ)) ×ˢ
    ((Finset.HasAntidiagonal.antidiagonal (p.1 + p.2)).filter (fun q ↦ q.1 ∈ A ∧ q.2 ∈ A))
  have hR : ((S ×ˢ S).biUnion R).card ≤ S.card ^ 2 * 4 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_biUnion_le_card_mul
    intro p _
    dsimp only [R]
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (card_repPairs A (p.1 + p.2)).le.trans (hcap _)
  have hedge : (D.biUnion (fun d ↦ F d ×ˢ F d)).card ≤ S.card ^ 2 * 4 := by
    refine le_trans ?_ hR
    refine Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_
    · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ h
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_product, F, T,
        Finset.mem_filter] at h
      obtain ⟨d, _, ⟨⟨⟨ha,hb⟩, hba⟩, hab⟩, ⟨⟨⟨hc,he⟩, hec⟩, hce⟩⟩ := h
      refine Finset.mem_biUnion.mpr ⟨(a,e), Finset.mem_product.mpr ⟨ha, he⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        mem_repPairs.mpr ⟨by change c + b = a + e; omega, hS c hc, hS b hb⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ _ ⟨⟨a',b'⟩,⟨c',e'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.1.1, h.2.2⟩, ⟨h.2.1, h.1.2⟩⟩
  have hdis : (D : Set ℕ).PairwiseDisjoint (fun d ↦ F d ×ˢ F d) := by
    intro i _ j _ hij
    change Disjoint (F i ×ˢ F i) (F j ×ˢ F j)
    rw [Finset.disjoint_left]
    intro q hi hj
    exact hij (((Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2)
  have henergy : ∑ d ∈ D, (F d).card ^ 2 ≤ S.card ^ 2 * 4 := by
    rw [Finset.card_biUnion hdis] at hedge
    simpa only [Finset.card_product, pow_two] using hedge
  have hcs := sq_sum_le_card_mul_sum_sq_nat D (fun d ↦ (F d).card)
  rw [hmass] at hcs
  by_cases hs : S.card = 0
  · simp [hs]
  change S.card ^ 2 ≤ 16 * D.card
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.pos_of_ne_zero hs) 2)
  calc
    S.card ^ 2 * S.card ^ 2 = (S.card ^ 2) ^ 2 := (pow_two _).symm
    _ ≤ (2 * T.card) ^ 2 := Nat.pow_le_pow_left ht _
    _ = 4 * T.card ^ 2 := by ring
    _ ≤ 4 * (D.card * (S.card ^ 2 * 4)) :=
      Nat.mul_le_mul_left _ (hcs.trans (Nat.mul_le_mul_left _ henergy))
    _ = S.card ^ 2 * (16 * D.card) := by ring

lemma blocks_in_annulus (A : Set ℕ) (u v P : ℕ) (hp : 0 < P) :
    (A ∩ Set.Icc (u * P + 1) (v * P)).ncard =
      ∑ i ∈ Finset.Ico u v, (A ∩ Set.Icc (i * P + 1) ((i + 1) * P)).ncard := by
  induction v with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (Nat.zero_le u),
      Set.Icc_eq_empty_of_lt (by simp : 0 * P < u * P + 1)]
    simp
  | succ v ih =>
    by_cases huv : u ≤ v
    · have hlo := Nat.mul_le_mul_right P huv
      have hhi := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self v) hp
      have hsplit : A ∩ Set.Icc (u * P + 1) ((v + 1) * P) =
          (A ∩ Set.Icc (u * P + 1) (v * P)) ∪
            (A ∩ Set.Icc (v * P + 1) ((v + 1) * P)) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨ha, hx, hy⟩
          by_cases h : x ≤ v * P
          · exact Or.inl ⟨ha, hx, h⟩
          · exact Or.inr ⟨ha, by omega, hy⟩
        · rintro (⟨ha, hx, hy⟩ | ⟨ha, hx, hy⟩)
          · exact ⟨ha, hx, hy.trans hhi.le⟩
          · exact ⟨ha, (Nat.add_le_add_right hlo 1).trans hx, hy⟩
      have hdis : Disjoint (A ∩ Set.Icc (u * P + 1) (v * P))
          (A ∩ Set.Icc (v * P + 1) ((v + 1) * P)) := by
        rw [Set.disjoint_left]
        intro x hx hy
        exact (Nat.not_succ_le_self (v * P)) (hy.2.1.trans hx.2.2)
      rw [hsplit, Finset.sum_Ico_succ_top huv, ← ih]
      exact Set.ncard_union_eq hdis
        ((Set.finite_Icc _ _).inter_of_right A) ((Set.finite_Icc _ _).inter_of_right A)
    · have hvu : v + 1 ≤ u := by omega
      have hb : (v + 1) * P < u * P + 1 :=
        Nat.lt_succ_of_le (Nat.mul_le_mul_right P hvu)
      rw [Finset.Ico_eq_empty_of_le hvu, Set.Icc_eq_empty_of_lt hb]
      simp

lemma dense_sq {A : Set ℕ}
    (hdense : (fun N : ℕ ↦ √(N : ℝ)) =O[atTop]
      (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ))) :
    ∃ K N₀ : ℕ, 0 < K ∧ ∀ N ≥ N₀, N ≤ K * (A ∩ Icc 1 N).ncard ^ 2 := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hdense
  obtain ⟨K, hK⟩ := exists_nat_gt (c ^ 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
  refine ⟨K, N₀, ?_, ?_⟩
  · exact_mod_cast (sq_nonneg c).trans_lt hK
  intro N hN
  have h := hN₀ N hN
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_natCast] at h
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow] at hs
  exact_mod_cast hs.trans (mul_le_mul_of_nonneg_right hK.le (sq_nonneg _))

open Classical in
lemma shell_bound (A : Set ℕ) (u v P : ℕ) (hp : 0 < P) (hcap : ∀ n, sumRep A n ≤ 4) :
    (A ∩ Set.Icc (u * P + 1) (v * P)).ncard ^ 2 ≤
      v * (16 * ∑ i ∈ Finset.Ico u v,
        let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
        ((S ×ˢ S).image (fun p ↦ p.1 - p.2)).card) := by
  let f := fun i : ℕ ↦ (A ∩ Set.Icc (i * P + 1) ((i + 1) * P)).ncard
  rw [blocks_in_annulus A u v P hp]
  refine (sq_sum_le_card_mul_sum_sq_nat (Finset.Ico u v) f).trans ?_
  refine Nat.mul_le_mul (by rw [Nat.card_Ico]; exact Nat.sub_le _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
  have hS : ∀ x ∈ S, x ∈ A := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have heq : (S : Set ℕ) = A ∩ Set.Icc (i * P + 1) ((i + 1) * P) := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_inter_iff, Set.mem_Icc]
    exact and_comm
  have hc : f i = S.card := by
    change (A ∩ Set.Icc (i * P + 1) ((i + 1) * P)).ncard = S.card
    rw [← Set.ncard_coe_finset, heq]
  rw [hc]
  exact gap_count hcap S hS

open Classical in
lemma gaps_below_width (A : Set ℕ) (P i : ℕ) :
    let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
    (S ×ˢ S).image (fun p ↦ p.1 - p.2) ⊆ Finset.range P := by
  intro S d hd
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
  simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Nat.add_mul,
    Nat.one_mul] at hxy
  apply Finset.mem_range.mpr
  dsimp
  omega

lemma prefix_estimate (A : Set ℕ) (M : ℕ) (hcap : ∀ n, sumRep A n ≤ 4) :
    (A ∩ Icc 1 M).ncard ^ 2 ≤ 16 * M := by
  classical
  let S := (Finset.Icc 1 M).filter (· ∈ A)
  have heq : (S : Set ℕ) = A ∩ Icc 1 M := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]
    exact and_comm
  have hr : (S ×ˢ S).image (fun p ↦ p.1 - p.2) ⊆ Finset.range M := by
    simpa only [S, zero_mul, zero_add, one_mul] using gaps_below_width A M 0
  rw [← heq, Set.ncard_coe_finset]
  exact (gap_count hcap S (fun _ hx ↦ (Finset.mem_filter.mp hx).2)).trans
    (Nat.mul_le_mul_left 16 ((Finset.card_le_card hr).trans_eq (Finset.card_range _)))

-- A square-root lower bound forces a positive density of block-gap incidences
-- in each geometric shell. The constant is independent of the shell index.
open Classical in
lemma incidence_lower {A : Set ℕ} (hcap : ∀ n, sumRep A n ≤ 4)
    (hdense : (fun N : ℕ ↦ √(N : ℝ)) =O[atTop] (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ))) :
    ∃ q C : ℕ, 2 ≤ q ∧ 0 < C ∧ ∀ j : ℕ, ∃ P₀ : ℕ, ∀ P ≥ P₀,
      P ≤ C * ∑ i ∈ Finset.Ico (q ^ j) (q ^ (j+1)),
        let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
        ((S ×ˢ S).image (fun p ↦ p.1 - p.2)).card := by
  obtain ⟨K, N₀, hK, hlarge⟩ := dense_sq hdense
  let q := 64 * K
  have hq : 2 ≤ q := by unfold q; omega
  refine ⟨q, 64 * K, hq, by omega, fun j ↦ ⟨N₀ + 1, fun P hP ↦ ?_⟩⟩
  let u := q ^ j
  let v := q ^ (j+1)
  have hv : 0 < v := pow_pos (by omega : 0 < q) _
  let X := (A ∩ Icc 1 (u * P)).ncard
  let Y := (A ∩ Icc (u * P + 1) (v * P)).ncard
  let G := ∑ i ∈ Finset.Ico u v,
    let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
    ((S ×ˢ S).image (fun p ↦ p.1 - p.2)).card
  have hxy : (A ∩ Icc 1 (v * P)).ncard ≤ X + Y := by
    have hs : A ∩ Icc 1 (v * P) ⊆ (A ∩ Icc 1 (u * P)) ∪ (A ∩ Icc (u * P + 1) (v * P)) := by
      rintro x ⟨hx, hx₁, hx₂⟩
      by_cases h : x ≤ u * P
      · exact Or.inl ⟨hx, hx₁, h⟩
      · exact Or.inr ⟨hx, by omega, hx₂⟩
    exact (Set.ncard_le_ncard hs (((finite_Icc _ _).inter_of_right A).union
      ((finite_Icc _ _).inter_of_right A))).trans (Set.ncard_union_le _ _)
  have hx : X ^ 2 ≤ 16 * (u * P) := prefix_estimate A _ hcap
  have hy : Y ^ 2 ≤ v * (16 * G) := shell_bound A u v P (by omega) hcap
  have he : v * P ≤ K * (2 * (16 * (u * P) + v * (16 * G))) := calc
    v * P ≤ K * (A ∩ Icc 1 (v * P)).ncard ^ 2 :=
      hlarge _ (le_trans (by omega : N₀ ≤ P) (Nat.le_mul_of_pos_left P hv))
    _ ≤ K * (X + Y) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hxy _)
    _ ≤ K * (2 * (X ^ 2 + Y ^ 2)) := by
      apply Nat.mul_le_mul_left
      nlinarith [sq_nonneg ((X : ℤ) - Y)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hx hy))
  have hvu : v = u * (64 * K) := pow_succ q j
  change P ≤ 64 * K * G
  refine Nat.le_of_mul_le_mul_left ?_ hv
  have hh : 2 * (v * P) ≤ v * P + v * (64 * K * G) := calc
    _ ≤ 2 * (K * (2 * (16 * (u * P) + v * (16 * G)))) := Nat.mul_le_mul_left 2 he
    _ = _ := by rw [hvu]; ring
  omega

lemma dispersed {ι : Type*} [DecidableEq ι] (I : Finset ι) (D : ι → Finset ℕ)
    (P C R : ℕ) (hr : 0 < R) (hlo : P ≤ C * ∑ i ∈ I, (D i).card)
    (htail : 2 * C * (∑ d ∈ (I.biUnion D).filter (fun d ↦ R < (I.filter fun i ↦ d ∈ D i).card),
      (I.filter fun i ↦ d ∈ D i).card) ≤ P) :
    P ≤ 2 * C * R * (I.biUnion D).card := by
  let U := I.biUnion D
  let m := fun d : ℕ ↦ (I.filter fun i ↦ d ∈ D i).card
  have count : (∑ i ∈ I, (D i).card) = ∑ d ∈ U, m d := by
    refine Eq.trans ?_ (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := I) (t := U) (fun i d ↦ d ∈ D i))
    refine Finset.sum_congr rfl fun i hi ↦ congrArg Finset.card ?_
    change D i = U.filter (fun d ↦ d ∈ D i)
    ext d
    rw [Finset.mem_filter]
    exact ⟨fun hd ↦ ⟨Finset.mem_biUnion.mpr ⟨i, hi, hd⟩, hd⟩, And.right⟩
  have bound : (∑ d ∈ U, m d) ≤ (∑ d ∈ U.filter (fun d ↦ R < m d), m d) + R * U.card := by
    rw [Finset.sum_filter, Nat.mul_comm R, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ ↦ by split <;> omega
  rw [count] at hlo
  have h := hlo.trans (Nat.mul_le_mul_left C bound)
  rw [Nat.mul_add] at h
  change 2 * C * (∑ d ∈ U.filter (fun d ↦ R < m d), m d) ≤ P at htail
  rw [Nat.mul_assoc] at htail
  change P ≤ 2 * C * R * U.card
  rw [Nat.mul_assoc (2 * C), Nat.mul_assoc 2]
  omega

-- Remove the gaps shared with other rows. The remaining sets are disjoint,
-- so some row loses at least half the guaranteed number of gaps.
lemma common_gap {ι : Type*} [DecidableEq ι] (J : Finset ι) (D : ι → Finset ℕ)
    (P B : ℕ) (hp : 0 < P) (hb : 0 < B) (hJ : J.card = 2 * B)
    (hr : ∀ i ∈ J, D i ⊆ Finset.range P)
    (hsize : ∀ i ∈ J, P ≤ B * (D i).card) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ P ≤ (2 * B) ^ 2 * (D i ∩ D j).card := by
  let U := fun i ↦ D i \ (J.erase i).biUnion D
  have hdis : (J : Set ι).PairwiseDisjoint U := by
    intro i _ j hj hij
    change Disjoint (U i) (U j)
    rw [Finset.disjoint_left]
    intro d hi hd
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, (Finset.mem_sdiff.mp hd).1⟩)
  have hsub : J.biUnion U ⊆ Finset.range P := by
    intro d hd
    obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.mp hd
    exact hr i hi (Finset.mem_sdiff.mp hdi).1
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J (fun i ↦ (U i).card)
    (Finset.card_pos.mp (by omega))
  have hu : 2 * B * (U i).card ≤ P := by
    calc
      2 * B * (U i).card = ∑ _ ∈ J, (U i).card := by
        rw [Finset.sum_const, smul_eq_mul, hJ]
      _ ≤ ∑ j ∈ J, (U j).card := Finset.sum_le_sum hmin
      _ = (J.biUnion U).card := (Finset.card_biUnion hdis).symm
      _ ≤ (Finset.range P).card := Finset.card_le_card hsub
      _ = P := Finset.card_range P
  let W := fun j ↦ D i ∩ D j
  have he : (J.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (J.erase i) (fun j ↦ (W j).card) he
  have hw : ((J.erase i).biUnion W).card ≤ 2 * B * (W j).card := by
    refine (Finset.card_biUnion_le_card_mul _ W _ hmax).trans ?_
    exact Nat.mul_le_mul_right _ (by rw [Finset.card_erase_of_mem hi, hJ]; omega)
  have hcov : D i ⊆ U i ∪ (J.erase i).biUnion W := by
    intro d hd
    by_cases h : d ∈ (J.erase i).biUnion D
    · obtain ⟨k, hk, hdk⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨k, hk, Finset.mem_inter.mpr ⟨hd, hdk⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hd, h⟩))
  have hcnt : (D i).card ≤ (U i).card + 2 * B * (W j).card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hw _))
  obtain ⟨hji, hjJ⟩ := Finset.mem_erase.mp hj
  refine ⟨i, hi, j, hjJ, Ne.symm hji, ?_⟩
  change P ≤ (2 * B) ^ 2 * (W j).card
  have hbig := hsize i hi
  have hscale := Nat.mul_le_mul_left (2 * B) hcnt
  rw [Nat.mul_add, Nat.mul_assoc 2 B (D i).card, ← Nat.mul_assoc (2 * B) (2 * B),
    ← pow_two] at hscale
  omega

open Classical in
/-- Within-shell concentration. Under a uniform lower bound on incidence,
infinitely many shells eventually have a small high-multiplicity tail,
with a single truncation level for all these shells. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) → ∀ q C : ℕ, 2 ≤ q → 0 < C →
    let I := fun j : ℕ ↦ Finset.Ico (q ^ j) (q ^ (j+1))
    let D := fun P i : ℕ ↦
      let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
      (S ×ˢ S).image (fun p ↦ p.1 - p.2)
    (∀ j : ℕ, ∃ P₀ : ℕ, ∀ P ≥ P₀, P ≤ C * ∑ i ∈ I j, (D P i).card) →
    ∃ R : ℕ, 0 < R ∧ ∃ J : Set ℕ, J.Infinite ∧ ∀ j ∈ J,
      ∃ P₀ : ℕ, ∀ P ≥ P₀,
        let m := fun d : ℕ ↦ ((I j).filter fun i ↦ d ∈ D P i).card
        2 * C * (∑ d ∈ ((I j).biUnion (D P)).filter (fun d ↦ R < m d), m d) ≤ P

open Classical in
/-- Across-shell overlap. From any infinite set of shell indices, select
a finite family whose gap unions have small pairwise intersections at
arbitrarily large common widths. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) → ∀ q B : ℕ, 2 ≤ q → 0 < B →
    ∀ J : Set ℕ, J.Infinite →
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ J ∧ T.card = 2 * B ∧
      ∀ P₀ : ℕ, ∃ P ≥ P₀,
        let U := fun j : ℕ ↦ (Finset.Ico (q ^ j) (q ^ (j+1))).biUnion fun i ↦
          let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
          (S ×ˢ S).image (fun p ↦ p.1 - p.2)
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (2 * B) ^ 2 * (U i ∩ U j).card < P

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R2.H1 := by
  classical
  intro htail hsep A hcap _ _ _ _ hdense
  obtain ⟨q, C, hq, hc, hlo⟩ := incidence_lower hcap hdense
  obtain ⟨R, hr, J, hj, hsmall⟩ := htail A hcap q C hq hc hlo
  let B := 2 * C * R
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨T, ht, hsize, hfind⟩ := hsep A hcap q B hq hb J hj
  let I := fun j : ℕ ↦ Finset.Ico (q ^ j) (q ^ (j+1))
  let D := fun P i : ℕ ↦
    let S := (Finset.Icc (i * P + 1) ((i + 1) * P)).filter (· ∈ A)
    (S ×ˢ S).image (fun p ↦ p.1 - p.2)
  have he : ∀ j ∈ T, ∃ p : ℕ, ∀ P ≥ p, P ≤ B * ((I j).biUnion (D P)).card := by
    intro j h
    obtain ⟨p, hp⟩ := hlo j
    obtain ⟨s, hs⟩ := hsmall j (ht h)
    exact ⟨max p s, fun P hP ↦ dispersed (I j) (D P) P C R hr
      (hp P ((le_max_left _ _).trans hP)) (hs P ((le_max_right _ _).trans hP))⟩
  have hsim : ∃ p : ℕ, ∀ P ≥ p, ∀ j ∈ T, P ≤ B * ((I j).biUnion (D P)).card := by
    have h : ∀ᶠ P : ℕ in atTop, ∀ j ∈ T, P ≤ B * ((I j).biUnion (D P)).card := by
      exact (eventually_all_finset T).mpr (fun j hj' ↦ eventually_atTop.mpr (he j hj'))
    exact eventually_atTop.mp h
  obtain ⟨p, hp⟩ := hsim
  obtain ⟨P, hP, hdis⟩ := hfind (p + 1)
  have hrange : ∀ j ∈ T, (I j).biUnion (D P) ⊆ Finset.range P := by
    intro j _ d hd
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hd
    exact gaps_below_width A P i hi
  obtain ⟨i, hi, j, hj', hij, hbig⟩ :=
    common_gap T (fun j ↦ (I j).biUnion (D P)) P B (by omega) hb hsize hrange
      (hp P (by omega))
  exact Nat.not_lt_of_ge hbig (hdis i hi j hj' hij)

end OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R2
