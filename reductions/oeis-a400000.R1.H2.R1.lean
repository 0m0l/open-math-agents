import OMAReductions.R_oeis_a400000_R1

/-!
# A400000 (`R1.H2.R1`): Slope-monotone threshold characterization & amortized potential reduction

We prove in full:
1. Monotonicity of the visibility count `V(a, n, h)` in `h` and `V(a, n, h) ≤ n`.
2. Equivalence of the fixed-point definition `IsCityBuildingSeq a` with the monotone threshold
   characterization `∀ n, IsLeast {h : ℕ | V(a, n, h) ≤ h} (a n)`.
3. Uniqueness of `IsCityBuildingSeq`, base values `a 0 = 0`, `a 1 = 1`, `a 2 = 1`, and bounds
   `1 ≤ a n` (for `n ≥ 1`) and `a n ≤ n`.
4. The amortized potential telescoping lemma: any `Φ : ℕ → ℕ` satisfying
   `2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k` implies
   `∀ᶠ n in atTop, (m + 1) * (∑ k ∈ Finset.range n, a k) ≤ (3 * (m + 1) + 1) * n`.

This reduces `OMA.R_oeis_a400000_R1.H2` without weakening to:
- `H1`: the coarse `m = 0` bound `∑_{k < n} a k ≤ 4 * n` eventually;
- `H2`: existence of the amortized potential `Φ` under the monotone threshold characterization
  and the coarse bound `∑_{k < n} a k ≤ 4 * n`.
-/

namespace OMA.R_oeis_a400000_R1_H2_R1

open Filter Classical

/-- Coarse `m = 0` milestone: eventually `∑ k < n, a k ≤ 4 * n`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a400000.IsCityBuildingSeq a →
    ∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n

/-- Amortized potential core under the monotone threshold characterization and coarse bound. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ,
    (∀ n : ℕ, IsLeast
      {h : ℕ | ((Finset.range n).filter (fun i =>
        ∀ j : ℕ, i < j → j < n →
          (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
            (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ h}
      (a n)) →
    (∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n) →
    ∀ m : ℕ, ∃ Φ : ℕ → ℕ, ∀ k : ℕ,
      2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k

lemma vis_filter_subset_of_le (a : ℕ → ℕ) (n : ℕ) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    (Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h₁ : ℤ) * ((j : ℤ) - (i : ℤ))) ⊆
    (Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h₂ : ℤ) * ((j : ℤ) - (i : ℤ))) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨hi.1, fun j hij hjn => ?_⟩
  have hsub : (0 : ℤ) ≤ (j : ℤ) - (i : ℤ) := by omega
  have hmul : (h₁ : ℤ) * ((j : ℤ) - (i : ℤ)) ≤ (h₂ : ℤ) * ((j : ℤ) - (i : ℤ)) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) hsub
  linarith [hi.2 j hij hjn]

lemma vis_card_mono (a : ℕ → ℕ) (n : ℕ) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h₁ : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤
    ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h₂ : ℤ) * ((j : ℤ) - (i : ℤ)))).card :=
  Finset.card_le_card (vis_filter_subset_of_le a n hle)

lemma vis_card_le (a : ℕ → ℕ) (n h : ℕ) :
    ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ n := by
  calc
    ((Finset.range n).filter _).card ≤ (Finset.range n).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Finset.card_range n

lemma isLeast_vis_le_of_isCityBuildingSeq {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) (n : ℕ) :
    IsLeast
      {h : ℕ | ((Finset.range n).filter (fun i =>
        ∀ j : ℕ, i < j → j < n →
          (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
            (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ h}
      (a n) := by
  have han := ha n
  refine ⟨le_of_eq han.1, ?_⟩
  intro h hh
  have hex : ∃ k : ℕ, ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (k : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ k :=
    ⟨h, hh⟩
  let k₀ := Nat.find hex
  have hk₀_le : ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (k₀ : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ k₀ :=
    Nat.find_spec hex
  have hk₀_eq : ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (k₀ : ℤ) * ((j : ℤ) - (i : ℤ)))).card = k₀ := by
    cases hk₀ : k₀ with
    | zero =>
      rw [hk₀] at hk₀_le
      exact Nat.eq_zero_of_le_zero hk₀_le
    | succ m =>
      have hm_lt : m < k₀ := by rw [hk₀]; exact Nat.lt_succ_self m
      have hm_not : ¬ ((Finset.range n).filter (fun i =>
          ∀ j : ℕ, i < j → j < n →
            (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
              (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (m : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ m :=
        Nat.find_min hex hm_lt
      have hm_gt : m + 1 ≤ ((Finset.range n).filter (fun i =>
          ∀ j : ℕ, i < j → j < n →
            (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
              (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (m : ℤ) * ((j : ℤ) - (i : ℤ)))).card :=
        Nat.lt_of_not_ge hm_not
      have hmono := vis_card_mono a n (Nat.le_succ m)
      have hle_k₀ : m + 1 ≤ ((Finset.range n).filter (fun i =>
          ∀ j : ℕ, i < j → j < n →
            (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
              (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + ((m + 1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ)))).card :=
        le_trans hm_gt hmono
      rw [hk₀] at hk₀_le
      exact le_antisymm hk₀_le hle_k₀
  have ha_le_k₀ : a n ≤ k₀ := han.2 hk₀_eq
  have hk₀_le_h : k₀ ≤ h := Nat.find_min' hex hh
  exact le_trans ha_le_k₀ hk₀_le_h

lemma cityBuildingSeq_unique {a b : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a)
    (hb : OMA.S_oeis_a400000.IsCityBuildingSeq b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hset :
        {h : ℕ | ((Finset.range n).filter (fun i =>
          ∀ j : ℕ, i < j → j < n →
            (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
              (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card = h} =
        {h : ℕ | ((Finset.range n).filter (fun i =>
          ∀ j : ℕ, i < j → j < n →
            (b j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
              (b i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card = h} := by
      ext h
      have hfilt :
          (Finset.range n).filter (fun i =>
            ∀ j : ℕ, i < j → j < n →
              (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
                (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ))) =
          (Finset.range n).filter (fun i =>
            ∀ j : ℕ, i < j → j < n →
              (b j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
                (b i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ))) := by
        apply Finset.filter_congr
        intro i hi
        rw [Finset.mem_range] at hi
        constructor <;> intro H j hij hjn
        · rw [← ih i hi, ← ih j hjn]
          exact H j hij hjn
        · rw [ih i hi, ih j hjn]
          exact H j hij hjn
      simp only [Set.mem_ofPred_eq, hfilt]
    have ha_n := ha n
    have hb_n := hb n
    rw [hset] at ha_n
    exact le_antisymm (ha_n.2 hb_n.1) (hb_n.2 ha_n.1)

lemma cityBuildingSeq_le {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) (n : ℕ) : a n ≤ n :=
  (isLeast_vis_le_of_isCityBuildingSeq ha n).2 (vis_card_le a n n)

lemma cityBuildingSeq_pos {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  have hmem : n - 1 ∈ (Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + ((a n : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun j hij hjn => ?_⟩
    omega
  have hcard : 1 ≤ ((Finset.range n).filter (fun i =>
      ∀ j : ℕ, i < j → j < n →
        (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + ((a n : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ)))).card :=
    Finset.card_pos.mpr ⟨n - 1, hmem⟩
  rw [(ha n).1] at hcard
  exact hcard

lemma cityBuildingSeq_zero {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) : a 0 = 0 :=
  Nat.eq_zero_of_le_zero (cityBuildingSeq_le ha 0)

lemma cityBuildingSeq_one {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) : a 1 = 1 :=
  le_antisymm (cityBuildingSeq_le ha 1) (cityBuildingSeq_pos ha le_rfl)

lemma cityBuildingSeq_two {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a400000.IsCityBuildingSeq a) : a 2 = 1 := by
  have h0 := cityBuildingSeq_zero ha
  have h1 := cityBuildingSeq_one ha
  have hcard : ((Finset.range 2).filter (fun i =>
      ∀ j : ℕ, i < j → j < 2 →
        (a j : ℤ) * ((2 : ℤ) - (i : ℤ)) ≤
          (a i : ℤ) * ((2 : ℤ) - (j : ℤ)) + ((1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ 1 := by
    have hsub : (Finset.range 2).filter (fun i =>
        ∀ j : ℕ, i < j → j < 2 →
          (a j : ℤ) * ((2 : ℤ) - (i : ℤ)) ≤
            (a i : ℤ) * ((2 : ℤ) - (j : ℤ)) + ((1 : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))) ⊆ {1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨hi2, hcond⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exfalso
        have hbad := hcond 1 (by omega) (by omega)
        rw [h0, h1] at hbad
        norm_num at hbad
      · rfl
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hle : a 2 ≤ 1 := (isLeast_vis_le_of_isCityBuildingSeq ha 2).2 hcard
  have hge : 1 ≤ a 2 := cityBuildingSeq_pos ha (by omega)
  exact le_antisymm hle hge

lemma potential_telescoping (a : ℕ → ℕ) (m : ℕ) (Φ : ℕ → ℕ)
    (hstep : ∀ k : ℕ, 2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k) (n : ℕ) :
    2 * (m + 1) * (∑ k ∈ Finset.range n, a k : ℕ) + Φ n ≤ (6 * (m + 1) + 1) * n + Φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hs := hstep n
    have hm : (6 * (m + 1) + 1) * (n + 1) = (6 * (m + 1) + 1) * n + (6 * (m + 1) + 1) := by ring
    rw [hm]
    omega

lemma potential_implies_bound (a : ℕ → ℕ) (m : ℕ) (Φ : ℕ → ℕ)
    (hstep : ∀ k : ℕ, 2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (m + 1) * (∑ k ∈ Finset.range n, a k : ℕ) ≤ (3 * (m + 1) + 1) * n := by
  refine Filter.eventually_atTop.2 ⟨Φ 0, fun n hn => ?_⟩
  have ht := potential_telescoping a m Φ hstep n
  have hm1 : (6 * (m + 1) + 1) * n + n = 2 * ((3 * (m + 1) + 1) * n) := by ring
  have hm2 : 2 * (m + 1) * (∑ k ∈ Finset.range n, a k : ℕ) =
      2 * ((m + 1) * (∑ k ∈ Finset.range n, a k : ℕ)) := by ring
  omega

theorem main : H1 → H2 → OMA.R_oeis_a400000_R1.H2 := by
  intro h1 h2 a ha m
  obtain ⟨Φ, hΦ⟩ := h2 a (isLeast_vis_le_of_isCityBuildingSeq ha) (h1 a ha) m
  exact potential_implies_bound a m Φ hΦ

end OMA.R_oeis_a400000_R1_H2_R1
