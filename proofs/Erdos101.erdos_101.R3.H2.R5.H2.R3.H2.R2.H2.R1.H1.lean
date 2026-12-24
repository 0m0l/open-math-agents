import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R3.H2.R5.H2.R3.H2.R2.H2.R1.H1`:
sampling an anchor set `S` with `|S|^2 ≤ |U|` retaining a quadratic family of certified lines,
via two-step incidence double-counting (`|B| ≥ (ε^2/4)|U|^2`) and uniform averaging over
`A.powersetCard (Nat.sqrt U.card)`.
-/

-- Credit: @longvvy

namespace Erdos101SampleAnchorsProof

open EuclideanGeometry
open scoped Classical

/-- Any line in `linesWithPointsFor 4 U` containing two distinct points `x ≠ y` equals `line[ℝ, x, y]`. -/
private lemma line_eq_of_mem_of_ne {U : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 U) {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    L = line[ℝ, x, y] := by
  rcases hL.1 with ⟨a, _, b, _, hab, rfl⟩
  have hle : line[ℝ, x, y] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hdir_le : (line[ℝ, x, y]).direction ≤ (line[ℝ, a, b]).direction :=
    AffineSubspace.direction_le hle
  have hfin_xy : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin_ab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hdir_eq : (line[ℝ, x, y]).direction = (line[ℝ, a, b]).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin_xy, hfin_ab])
  have hmem_xy : x ∈ line[ℝ, x, y] := left_mem_affineSpan_pair ℝ x y
  refine le_antisymm ?_ hle
  intro z hz
  have hsub : z -ᵥ x ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hz hx
  rw [← hdir_eq] at hsub
  have := AffineSubspace.vadd_mem_of_mem_direction hsub hmem_xy
  simpa [vsub_vadd] using this

/-- Every line in `linesWithPointsFor 4 (U : Set ℝ²)` contains exactly 4 points of `U`. -/
private lemma card_filter_mem_line_eq_four {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun y => y ∈ L)).card = 4 := by
  have hset : ((U.filter (fun y => y ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext y
    simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

/-- Two-step incidence double-counting: linear degree on every marked point implies `4|B| ≥ ε^2|U|^2`. -/
private lemma four_mul_card_B_ge {U : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : B.Nonempty)
    {p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²}
    (hp : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      Function.Injective (p L) ∧ ∀ i, p L i ∈ U ∧ p L i ∈ L)
    {ε : ℝ} (hε : 0 < ε)
    (hdeg : ∀ L ∈ B, ∀ i, ε * U.card < ((B.filter (fun M => p L i ∈ M)).card : ℝ)) :
    ε ^ 2 * (U.card : ℝ) ^ 2 ≤ 4 * (B.card : ℝ) := by
  rcases hB with ⟨L₀, hL₀⟩
  set x₀ := p L₀ 0
  let B₀ := B.filter (fun M => x₀ ∈ M)
  have hB₀_gt : ε * U.card < (B₀.card : ℝ) := hdeg L₀ hL₀ 0
  let idx (M : AffineSubspace ℝ ℝ²) : Fin 4 := if p M 0 ≠ x₀ then 0 else 1
  let yOf (M : AffineSubspace ℝ ℝ²) : ℝ² := p M (idx M)
  have hyOf_ne (M : AffineSubspace ℝ ℝ²) (hM : M ∈ B) : yOf M ≠ x₀ := by
    dsimp only [yOf, idx]
    split_ifs with h0
    · exact h0
    · push Not at h0
      intro h1
      have : (0 : Fin 4) = 1 := (hp M hM).2.1 (h0.trans h1.symm)
      exact absurd this (by decide)
  have hinj : Set.InjOn yOf (B₀ : Set (AffineSubspace ℝ ℝ²)) := by
    intro M₁ hM₁ M₂ hM₂ heq
    have h1 := Finset.mem_filter.mp hM₁
    have h2 := Finset.mem_filter.mp hM₂
    have e1 : M₁ = line[ℝ, x₀, yOf M₁] :=
      line_eq_of_mem_of_ne (hp M₁ h1.1).1 h1.2 ((hp M₁ h1.1).2.2 (idx M₁)).2 (hyOf_ne M₁ h1.1).symm
    have e2 : M₂ = line[ℝ, x₀, yOf M₂] :=
      line_eq_of_mem_of_ne (hp M₂ h2.1).1 h2.2 ((hp M₂ h2.1).2.2 (idx M₂)).2 (hyOf_ne M₂ h2.1).symm
    rw [e1, e2, heq]
  let Y := B₀.image yOf
  have hY_card : Y.card = B₀.card := Finset.card_image_of_injOn hinj
  have hY_sub : Y ⊆ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨M, hM, rfl⟩
    exact ((hp M (Finset.mem_filter.mp hM).1).2.2 (idx M)).1
  have hY_deg : ∀ y ∈ Y, ε * U.card < ((B.filter (fun M => y ∈ M)).card : ℝ) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨M, hM, rfl⟩
    exact hdeg M (Finset.mem_filter.mp hM).1 (idx M)
  -- Double count incidences between Y and B
  have hdouble :
      ∑ y ∈ Y, (B.filter (fun M => y ∈ M)).card =
        ∑ M ∈ B, (Y.filter (fun y => y ∈ M)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlower : ε ^ 2 * (U.card : ℝ) ^ 2 ≤
      ∑ y ∈ Y, ((B.filter (fun M => y ∈ M)).card : ℝ) := by
    calc ε ^ 2 * (U.card : ℝ) ^ 2
        = (ε * U.card) * (ε * U.card) := by ring
      _ ≤ (Y.card : ℝ) * (ε * U.card) := by
          rw [hY_card]
          exact mul_le_mul_of_nonneg_right hB₀_gt.le (by positivity)
      _ = ∑ _y ∈ Y, (ε * U.card) := by simp
      _ ≤ ∑ y ∈ Y, ((B.filter (fun M => y ∈ M)).card : ℝ) :=
          Finset.sum_le_sum fun y hy => (hY_deg y hy).le
  have hupper_nat : ∑ M ∈ B, (Y.filter (fun y => y ∈ M)).card ≤ 4 * B.card := by
    calc ∑ M ∈ B, (Y.filter (fun y => y ∈ M)).card
        ≤ ∑ M ∈ B, (U.filter (fun y => y ∈ M)).card :=
          Finset.sum_le_sum fun M _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ hY_sub)
      _ = ∑ _M ∈ B, 4 :=
          Finset.sum_congr rfl fun M hM => card_filter_mem_line_eq_four (hp M hM).1
      _ = 4 * B.card := by simp [mul_comm]
  have hdouble_real :
      (∑ y ∈ Y, ((B.filter (fun M => y ∈ M)).card : ℝ)) =
        (∑ M ∈ B, ((Y.filter (fun y => y ∈ M)).card : ℝ)) := by
    exact_mod_cast hdouble
  have hupper : (∑ M ∈ B, ((Y.filter (fun y => y ∈ M)).card : ℝ)) ≤ 4 * (B.card : ℝ) := by
    exact_mod_cast hupper_nat
  linarith

/-- One-step binomial identity: `a * (a - 1).choose (m - 1) = m * a.choose m` for `1 ≤ m ≤ a`. -/
private lemma mul_choose_sub_one {a m : ℕ} (hm : 1 ≤ m) (hma : m ≤ a) :
    a * (a - 1).choose (m - 1) = m * a.choose m := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  simpa [Nat.succ_eq_add_one, mul_comm] using Nat.add_one_mul_choose_eq a' m'

/-- Iterated binomial identity for `k ≤ m ≤ a`. -/
private lemma choose_sub_mul_prod {a m k : ℕ} (hkm : k ≤ m) (hma : m ≤ a) :
    (a - k).choose (m - k) * (∏ i ∈ Finset.range k, (a - i)) =
      a.choose m * (∏ i ∈ Finset.range k, (m - i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (a - k) * (a - (k + 1)).choose (m - (k + 1)) =
        (m - k) * (a - k).choose (m - k) := by
      have h1 : a - (k + 1) = (a - k) - 1 := by omega
      have h2 : m - (k + 1) = (m - k) - 1 := by omega
      rw [h1, h2]
      exact mul_choose_sub_one (by omega) (by omega)
    have hih := ih (by omega)
    calc (a - (k + 1)).choose (m - (k + 1)) * ((∏ i ∈ Finset.range k, (a - i)) * (a - k))
        = ((a - k) * (a - (k + 1)).choose (m - (k + 1))) * (∏ i ∈ Finset.range k, (a - i)) := by ring
      _ = ((m - k) * (a - k).choose (m - k)) * (∏ i ∈ Finset.range k, (a - i)) := by rw [hstep]
      _ = (m - k) * ((a - k).choose (m - k) * (∏ i ∈ Finset.range k, (a - i))) := by ring
      _ = (m - k) * (a.choose m * (∏ i ∈ Finset.range k, (m - i))) := by rw [hih]
      _ = a.choose m * ((∏ i ∈ Finset.range k, (m - i)) * (m - k)) := by ring

/-- Number of `m`-element subsets of `A` containing a given `W ⊆ A` of size `≤ m`. -/
private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    {A W : Finset α} (hWA : W ⊆ A) {m : ℕ} (hWm : W.card ≤ m) :
    ((A.powersetCard m).filter (fun S => W ⊆ S)).card =
      (A.card - W.card).choose (m - W.card) := by
  rw [← Finset.card_sdiff_of_subset hWA, ← Finset.card_powersetCard (m - W.card) (A \ W)]
  refine Finset.card_bij (fun S _ => S \ W) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hWS⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hSA, hScard⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hSA Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hWS, hScard]
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (Finset.mem_filter.mp hS₁).2
    have h2 := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hdisj : Disjoint W T :=
      Disjoint.mono_right hTsub Finset.disjoint_sdiff
    refine ⟨W ∪ T, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset hWA (hTsub.trans Finset.sdiff_subset), ?_⟩,
        Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    · exact Finset.union_sdiff_cancel_left hdisj

end Erdos101SampleAnchorsProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  open EuclideanGeometry Erdos101SampleAnchorsProof in
  intro K ε hε
  obtain ⟨C, hC_eq⟩ : ∃ C : ℕ, C = (4 * (K + 1)) ^ 16 := ⟨(4 * (K + 1)) ^ 16, rfl⟩
  have hC_pos : 0 < C := by
    rw [hC_eq]
    exact pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos K)) 16
  refine ⟨ε ^ 2 / (4 * (C : ℝ)),
    div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) (Nat.cast_pos.mpr hC_pos)), 1024, ?_⟩
  intro U hU A hA B hB p hp _hnc hdeg W hW
  have hB_bound : ε ^ 2 * (U.card : ℝ) ^ 2 ≤ 4 * (B.card : ℝ) :=
    four_mul_card_B_ge hB hp hε hdeg
  set m := Nat.sqrt U.card
  have hm_sq : m ^ 2 ≤ U.card := by simpa [sq] using Nat.sqrt_le U.card
  have hm_ge32 : 32 ≤ m := Nat.le_sqrt.mpr (by omega)
  by_cases hAm : A.card ≤ m
  · -- Case 1: A itself fits within the budget |S|^2 ≤ |U|
    refine ⟨A, (Nat.pow_le_pow_left hAm 2).trans hm_sq, ?_⟩
    have hfilter : B.filter (fun L => W L ⊆ A) = B :=
      Finset.filter_true_of_mem fun L hL => (hW L hL).1
    rw [hfilter]
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_pos
    have hdiv : ε ^ 2 / (4 * (C : ℝ)) * (U.card : ℝ) ^ 2 ≤ ε ^ 2 / 4 * (U.card : ℝ) ^ 2 := by
      have h1 : ε ^ 2 / (4 * (C : ℝ)) ≤ ε ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  · -- Case 2: m < A.card; average over all m-element subsets of A
    push Not at hAm
    have hma : m ≤ A.card := hAm.le
    -- Show A.card ≤ 2 * (K + 1) * m
    have hU_lt : U.card < (m + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt U.card
      simpa [sq] using this
    have hA_le_lin : A.card ≤ 2 * (K + 1) * m := by
      have hsq : A.card ^ 2 ≤ (2 * (K + 1) * m) ^ 2 := by
        have h4m : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by
          have h2m : m + 1 ≤ 2 * m := by omega
          calc (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left h2m 2
            _ = 4 * m ^ 2 := by ring
        have hK4 : K * (4 * m ^ 2) ≤ (2 * (K + 1) * m) ^ 2 := by
          have hKsq : K ≤ (K + 1) ^ 2 := by
            calc K ≤ K + 1 := Nat.le_succ K
              _ ≤ (K + 1) * (K + 1) := Nat.le_mul_self (K + 1)
              _ = (K + 1) ^ 2 := (sq _).symm
          calc K * (4 * m ^ 2) ≤ (K + 1) ^ 2 * (4 * m ^ 2) := Nat.mul_le_mul_right _ hKsq
            _ = (2 * (K + 1) * m) ^ 2 := by ring
        calc A.card ^ 2 ≤ K * U.card := hA
          _ ≤ K * (m + 1) ^ 2 := Nat.mul_le_mul_left K hU_lt.le
          _ ≤ K * (4 * m ^ 2) := Nat.mul_le_mul_left K h4m
          _ ≤ (2 * (K + 1) * m) ^ 2 := hK4
      by_contra hlt
      push Not at hlt
      have : (2 * (K + 1) * m) ^ 2 < A.card ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    -- For every L ∈ B, C * ((A.powersetCard m).filter (W L ⊆ ·)).card ≥ (A.powersetCard m).card
    let ℱ := A.powersetCard m
    have hℱ_card : ℱ.card = A.card.choose m := Finset.card_powersetCard m A
    have hℱ_pos : 0 < ℱ.card := by
      rw [hℱ_card]
      exact Nat.choose_pos hma
    have hline_prob : ∀ L ∈ B,
        ℱ.card ≤ C * (ℱ.filter (fun S => W L ⊆ S)).card := by
      intro L hL
      have hWA : W L ⊆ A := (hW L hL).1
      have hW16 : (W L).card ≤ 16 := (hW L hL).2
      set k := (W L).card
      have hkm : k ≤ m := by omega
      rw [hℱ_card, card_powersetCard_filter_subset hWA hkm]
      have hid := choose_sub_mul_prod hkm hma
      have hprod_pos : 0 < ∏ i ∈ Finset.range k, (A.card - i) := by
        refine Finset.prod_pos fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        omega
      have hprod_le : ∏ i ∈ Finset.range k, (A.card - i) ≤
          C * ∏ i ∈ Finset.range k, (m - i) := by
        calc ∏ i ∈ Finset.range k, (A.card - i)
            ≤ ∏ i ∈ Finset.range k, (4 * (K + 1) * (m - i)) := by
              refine Finset.prod_le_prod' fun i hi => ?_
              have hi' := Finset.mem_range.mp hi
              have hm2 : m ≤ 2 * (m - i) := by omega
              calc A.card - i ≤ A.card := Nat.sub_le _ _
                _ ≤ 2 * (K + 1) * m := hA_le_lin
                _ ≤ 2 * (K + 1) * (2 * (m - i)) := Nat.mul_le_mul_left _ hm2
                _ = 4 * (K + 1) * (m - i) := by ring
          _ = (4 * (K + 1)) ^ k * ∏ i ∈ Finset.range k, (m - i) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          _ ≤ C * ∏ i ∈ Finset.range k, (m - i) := by
              rw [hC_eq]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hW16)
      have hmul_le :
          A.card.choose m * (∏ i ∈ Finset.range k, (A.card - i)) ≤
            (C * (A.card - k).choose (m - k)) * (∏ i ∈ Finset.range k, (A.card - i)) := by
        calc A.card.choose m * (∏ i ∈ Finset.range k, (A.card - i))
            ≤ A.card.choose m * (C * ∏ i ∈ Finset.range k, (m - i)) :=
              Nat.mul_le_mul_left _ hprod_le
          _ = C * (A.card.choose m * ∏ i ∈ Finset.range k, (m - i)) := by ring
          _ = C * ((A.card - k).choose (m - k) * ∏ i ∈ Finset.range k, (A.card - i)) := by
              rw [← hid]
          _ = (C * (A.card - k).choose (m - k)) * ∏ i ∈ Finset.range k, (A.card - i) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_le hprod_pos
    -- Double count over (S, L) ∈ ℱ × B with W L ⊆ S
    have hsum_ge : B.card * ℱ.card ≤
        C * ∑ S ∈ ℱ, (B.filter (fun L => W L ⊆ S)).card := by
      have hswap : ∑ S ∈ ℱ, (B.filter (fun L => W L ⊆ S)).card =
          ∑ L ∈ B, (ℱ.filter (fun S => W L ⊆ S)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc B.card * ℱ.card
          = ∑ _L ∈ B, ℱ.card := by simp
        _ ≤ ∑ L ∈ B, C * (ℱ.filter (fun S => W L ⊆ S)).card :=
            Finset.sum_le_sum fun L hL => hline_prob L hL
    -- Pigeonhole: some S ∈ ℱ achieves at least the average
    have hexists : ∃ S ∈ ℱ, B.card ≤ C * (B.filter (fun L => W L ⊆ S)).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ S ∈ ℱ, C * (B.filter (fun L => W L ⊆ S)).card < ∑ _S ∈ ℱ, B.card :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hℱ_pos) hall
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm ℱ.card B.card] at hlt
      exact absurd hlt (not_lt_of_ge hsum_ge)
    rcases hexists with ⟨S, hSℱ, hSgood⟩
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hSℱ).2
    refine ⟨S, by rw [hScard]; exact hm_sq, ?_⟩
    have hSgood_r : (B.card : ℝ) ≤ (C : ℝ) * ((B.filter (fun L => W L ⊆ S)).card : ℝ) := by
      exact_mod_cast hSgood
    have hC_pos_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hC_pos_r)]
    linarith
