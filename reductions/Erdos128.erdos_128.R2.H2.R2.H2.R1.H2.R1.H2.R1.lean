import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2
-- Credit: @sbeurms

/-!
# Universal Reduction of `Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H2` (all `i ≥ 4`) to 11 Variables

Eliminates the infinite parameter `i ≥ 4` and all higher Vega graph combinatorics `Υᵢ⁰⁰`:
1. Proves Trybula's 3-partite triangle-free density inequality `tripartite_tf_trybula`:
   `d01 + d12 * d20 ≤ 1 ∨ d12 + d20 * d01 ≤ 1 ∨ d20 + d01 * d12 ≤ 1`.
2. Decomposes `Υᵢ⁰⁰` into 11 parts (the 3 cyclic core blocks `P₀, P₁, P₂` and the 8 outer vertices),
   extracts all 14 quotient independent-set bounds `< 2/5`, applies `Z₃` cyclic symmetry to assume
   `d01 + d12 * d20 ≤ 1`, and pulls back any 11-variable sparse half proportionally to `Υᵢ⁰⁰`.
3. Splits the resulting fixed 11-variable polynomial problem into two regimes:
   - `H1`: small core `w 0 + w 1 + w 2 ≤ 1 / 3` (shell-dominated regime, `w(B₀ ∪ B₁) ≥ 2/3`).
   - `H2`: large core `1 / 3 < w 0 + w 1 + w 2 ∧ w 0 + w 1 + w 2 ≤ 1 / 2` (Trybula-core regime).
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    0 ≤ d01 → d01 ≤ 1 → 0 ≤ d12 → d12 ≤ 1 → 0 ≤ d20 → d20 ≤ 1 →
    d01 + d12 * d20 ≤ 1 →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

def H2 : Prop :=
  ∀ (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ),
    (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    1 / 3 < w 0 + w 1 + w 2 → w 0 + w 1 + w 2 ≤ 1 / 2 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    0 ≤ d01 → d01 ≤ 1 → 0 ≤ d12 → d12 ≤ 1 → 0 ≤ d20 → d20 ≤ 1 →
    d01 + d12 * d20 ≤ 1 →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

open Finset

/- ### Part 1: Universal 3-Partite Triangle-Free Density Bound -/

/-- 2-point support reduction for any finite discrete probability distribution on `[0, 1]`. -/
lemma two_point_support_reduction {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      ∀ (p u : α → ℝ) (f : ℝ → ℝ),
        (∀ i ∈ S, 0 ≤ p i) →
        (∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) →
        (∑ i ∈ S, p i) = 1 →
        ∃ u₁ u₂ t : ℝ, 0 ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
          t * u₁ + (1 - t) * u₂ = ∑ i ∈ S, p i * u i ∧
          ∑ i ∈ S, p i * f (u i) ≤ t * f u₁ + (1 - t) * f u₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard p u f hp hu hsum
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      simp at hsum
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Finset.sum_singleton] at hsum ⊢
      have hua := hu a (Finset.mem_singleton_self a)
      refine ⟨u a, u a, 1, hua.1, le_rfl, hua.2, by norm_num, by norm_num, ?_, ?_⟩
      · rw [hsum]; ring
      · rw [hsum]; linarith
    by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hpa := hp a (by simp)
      have hpb := hp b (by simp)
      have hua := hu a (by simp)
      have hub := hu b (by simp)
      simp only [Finset.sum_pair hab] at hsum ⊢
      rcases le_total (u a) (u b) with hle | hle
      · refine ⟨u a, u b, p a, hua.1, hle, hub.2, hpa, by linarith, ?_, ?_⟩
        · have : 1 - p a = p b := by linarith
          rw [this]
        · have : 1 - p a = p b := by linarith
          rw [this]
      · refine ⟨u b, u a, p b, hub.1, hle, hua.2, hpb, by linarith, ?_, ?_⟩
        · have : 1 - p b = p a := by linarith
          rw [this]; ring
        · have : 1 - p b = p a := by linarith
          rw [this]; linarith
    -- Case k ≥ 3
    have hk3 : 3 ≤ k := by omega
    -- First eliminate any zero-weight point
    by_cases hzero : ∃ a ∈ S, p a = 0
    · obtain ⟨a, haS, hpa0⟩ := hzero
      have hcard' : (S.erase a).card = k - 1 := by
        rw [Finset.card_erase_of_mem haS, hcard]
      have hsum' : ∑ i ∈ S.erase a, p i = 1 := by
        have := Finset.add_sum_erase S p haS
        linarith
      have hsumu' : ∑ i ∈ S.erase a, p i * u i = ∑ i ∈ S, p i * u i := by
        have := Finset.add_sum_erase S (fun i => p i * u i) haS
        rw [hpa0, zero_mul, zero_add] at this
        exact this
      have hsumf' : ∑ i ∈ S.erase a, p i * f (u i) = ∑ i ∈ S, p i * f (u i) := by
        have := Finset.add_sum_erase S (fun i => p i * f (u i)) haS
        rw [hpa0, zero_mul, zero_add] at this
        exact this
      obtain ⟨u₁, u₂, t, h1, h2, h3, h4, h5, hmean, hval⟩ :=
        ih (k - 1) (by omega) (S.erase a) hcard' p u f
          (fun i hi => hp i (Finset.mem_of_mem_erase hi))
          (fun i hi => hu i (Finset.mem_of_mem_erase hi)) hsum'
      exact ⟨u₁, u₂, t, h1, h2, h3, h4, h5, hmean.trans hsumu', hsumf' ▸ hval⟩
    push Not at hzero
    have hp_pos : ∀ i ∈ S, 0 < p i := fun i hi => lt_of_le_of_ne (hp i hi) (Ne.symm (hzero i hi))
    -- Pick 3 distinct elements a₀, b₀, c₀ ∈ S
    have hcard_pos : 0 < S.card := by omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hcard_pos
    have hcard1 : 0 < (S.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hcard1
    have hcard2 : 0 < ((S.erase x₀).erase y₀).card := by
      rw [Finset.card_erase_of_mem hy₀, Finset.card_erase_of_mem hx₀]; omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard2
    have hy₀S : y₀ ∈ S := Finset.mem_of_mem_erase hy₀
    have hz₀S : z₀ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀)
    have hxy : x₀ ≠ y₀ := (Finset.ne_of_mem_erase hy₀).symm
    have hxz : x₀ ≠ z₀ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz₀)).symm
    have hyz : y₀ ≠ z₀ := (Finset.ne_of_mem_erase hz₀).symm
    -- Sort {x₀, y₀, z₀} into a, b, c with u a ≤ u b ≤ u c
    have hex_sorted : ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        u a ≤ u b ∧ u b ≤ u c := by
      rcases le_total (u x₀) (u y₀) with h1 | h1 <;>
      rcases le_total (u y₀) (u z₀) with h2 | h2 <;>
      rcases le_total (u x₀) (u z₀) with h3 | h3
      · exact ⟨x₀, y₀, z₀, hx₀, hy₀S, hz₀S, hxy, hxz, hyz, h1, h2⟩
      · exact ⟨x₀, y₀, z₀, hx₀, hy₀S, hz₀S, hxy, hxz, hyz, h1, h2⟩
      · exact ⟨x₀, z₀, y₀, hx₀, hz₀S, hy₀S, hxz, hxy, hyz.symm, h3, h2⟩
      · exact ⟨z₀, x₀, y₀, hz₀S, hx₀, hy₀S, hxz.symm, hyz.symm, hxy, h3, h1⟩
      · exact ⟨y₀, x₀, z₀, hy₀S, hx₀, hz₀S, hxy.symm, hyz, hxz, h1, h3⟩
      · exact ⟨y₀, z₀, x₀, hy₀S, hz₀S, hx₀, hyz, hxy.symm, hxz.symm, h2, h3⟩
      · exact ⟨z₀, y₀, x₀, hz₀S, hy₀S, hx₀, hyz.symm, hxz.symm, hxy.symm, h2, h1⟩
      · exact ⟨z₀, y₀, x₀, hz₀S, hy₀S, hx₀, hyz.symm, hxz.symm, hxy.symm, h2, h1⟩
    obtain ⟨a, b, c, haS, hbS, hcS, hab, hac, hbc, huab, hubc⟩ := hex_sorted
    -- Helper to merge two equal-u points r into s (r ≠ s, u r = u s)
    have merge_eq : ∀ r s : α, r ∈ S → s ∈ S → r ≠ s → u r = u s →
        ∃ u₁ u₂ t : ℝ, 0 ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
          t * u₁ + (1 - t) * u₂ = ∑ i ∈ S, p i * u i ∧
          ∑ i ∈ S, p i * f (u i) ≤ t * f u₁ + (1 - t) * f u₂ := by
      intro r s hrS hsS hrs hurs
      let p' : α → ℝ := fun i => if i = s then p s + p r else p i
      have hsEr : s ∈ S.erase r := Finset.mem_erase.mpr ⟨hrs.symm, hsS⟩
      have hcard' : (S.erase r).card = k - 1 := by rw [Finset.card_erase_of_mem hrS, hcard]
      have hsum_gen : ∀ g : α → ℝ, g r = g s →
          ∑ i ∈ S.erase r, p' i * g i = ∑ i ∈ S, p i * g i := by
        intro g hgrs
        have h1 : ∑ i ∈ S.erase r, p' i * g i =
            p' s * g s + ∑ i ∈ (S.erase r).erase s, p' i * g i :=
          (Finset.add_sum_erase (S.erase r) (fun i => p' i * g i) hsEr).symm
        have h2 : ∑ i ∈ (S.erase r).erase s, p' i * g i =
            ∑ i ∈ (S.erase r).erase s, p i * g i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have his : i ≠ s := Finset.ne_of_mem_erase hi
          simp [p', his]
        have h3 : ∑ i ∈ S, p i * g i =
            p r * g r + (p s * g s + ∑ i ∈ (S.erase r).erase s, p i * g i) := by
          rw [← Finset.add_sum_erase S (fun i => p i * g i) hrS,
              ← Finset.add_sum_erase (S.erase r) (fun i => p i * g i) hsEr]
        rw [h1, h2, h3, hgrs]
        simp only [p', if_pos rfl]
        ring
      have hp' : ∀ i ∈ S.erase r, 0 ≤ p' i := by
        intro i hi
        dsimp only [p']
        split_ifs
        · linarith [hp s hsS, hp r hrS]
        · exact hp i (Finset.mem_of_mem_erase hi)
      have hsum' : ∑ i ∈ S.erase r, p' i = 1 := by
        have := hsum_gen (fun _ => 1) rfl
        simp only [mul_one] at this
        rw [this, hsum]
      obtain ⟨u₁, u₂, t, h1, h2, h3, h4, h5, hmean, hval⟩ :=
        ih (k - 1) (by omega) (S.erase r) hcard' p' u f hp'
          (fun i hi => hu i (Finset.mem_of_mem_erase hi)) hsum'
      refine ⟨u₁, u₂, t, h1, h2, h3, h4, h5, ?_, ?_⟩
      · rw [hmean, hsum_gen u hurs]
      · rw [← hsum_gen (fun i => f (u i)) (congrArg f hurs)]; exact hval
    by_cases heq1 : u a = u b
    · exact merge_eq a b haS hbS hab heq1
    by_cases heq2 : u b = u c
    · exact merge_eq c b hcS hbS hbc.symm heq2.symm
    -- Now strictly u a < u b < u c
    have huab_lt : u a < u b := lt_of_le_of_ne huab heq1
    have hubc_lt : u b < u c := lt_of_le_of_ne hubc heq2
    have huac_pos : 0 < u c - u a := by linarith
    set θ := (u b - u a) / (u c - u a)
    have hθ0 : 0 < θ := div_pos (by linarith) huac_pos
    have hθ1 : θ < 1 := (div_lt_one huac_pos).mpr (by linarith)
    have h1mθ : 0 < 1 - θ := by linarith
    have hub_eq : (1 - θ) * u a + θ * u c = u b := by
      dsimp only [θ]
      field_simp [ne_of_gt huac_pos]
      ring
    -- Helper for linear 3-point shift Δa, Δb, Δc summing to 0 with Δa*u a + Δb*u b + Δc*u c = 0
    have sum_three_split : ∀ (q : α → ℝ) (g : α → ℝ),
        ∑ i ∈ S, q i * g i =
          q a * g a + q b * g b + q c * g c +
          ∑ i ∈ ((S.erase a).erase b).erase c, q i * g i := by
      intro q g
      have hb1 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hc2 : c ∈ (S.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hcS⟩⟩
      rw [← Finset.add_sum_erase S (fun i => q i * g i) haS,
          ← Finset.add_sum_erase (S.erase a) (fun i => q i * g i) hb1,
          ← Finset.add_sum_erase ((S.erase a).erase b) (fun i => q i * g i) hc2]
      ring
    have shift_reduce : ∀ (r : α) (hr : r = a ∨ r = b ∨ r = c) (p' : α → ℝ),
        p' r = 0 →
        (∀ i ∈ S, 0 ≤ p' i) →
        (∀ i ∈ ((S.erase a).erase b).erase c, p' i = p i) →
        p' a + p' b + p' c = p a + p b + p c →
        p' a * u a + p' b * u b + p' c * u c = p a * u a + p b * u b + p c * u c →
        p a * f (u a) + p b * f (u b) + p c * f (u c) ≤
          p' a * f (u a) + p' b * f (u b) + p' c * f (u c) →
        ∃ u₁ u₂ t : ℝ, 0 ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
          t * u₁ + (1 - t) * u₂ = ∑ i ∈ S, p i * u i ∧
          ∑ i ∈ S, p i * f (u i) ≤ t * f u₁ + (1 - t) * f u₂ := by
      intro r hr p' hpr0 hp'0 hp'rest hsp hsu hsf
      have hrS : r ∈ S := by rcases hr with rfl | rfl | rfl <;> assumption
      have hcard' : (S.erase r).card = k - 1 := by rw [Finset.card_erase_of_mem hrS, hcard]
      have hrest : ∀ g : α → ℝ,
          ∑ i ∈ ((S.erase a).erase b).erase c, p' i * g i =
          ∑ i ∈ ((S.erase a).erase b).erase c, p i * g i := fun g =>
        Finset.sum_congr rfl fun i hi => by rw [hp'rest i hi]
      have hsum_p' : ∑ i ∈ S, p' i = 1 := by
        have h1 := sum_three_split p' (fun _ => 1)
        have h2 := sum_three_split p (fun _ => 1)
        simp only [mul_one] at h1 h2
        have h3 := hrest (fun _ => 1)
        simp only [mul_one] at h3
        linarith
      have hsum_er : ∑ i ∈ S.erase r, p' i = 1 := by
        have := Finset.add_sum_erase S p' hrS
        rw [hpr0, zero_add] at this; linarith
      have hsumu_eq : ∑ i ∈ S.erase r, p' i * u i = ∑ i ∈ S, p i * u i := by
        have h0 := Finset.add_sum_erase S (fun i => p' i * u i) hrS
        rw [hpr0, zero_mul, zero_add] at h0
        rw [h0, sum_three_split p' u, sum_three_split p u, hrest u, hsu]
      have hsumf_le : ∑ i ∈ S, p i * f (u i) ≤ ∑ i ∈ S.erase r, p' i * f (u i) := by
        have h0 := Finset.add_sum_erase S (fun i => p' i * f (u i)) hrS
        rw [hpr0, zero_mul, zero_add] at h0
        rw [h0, sum_three_split p' (fun i => f (u i)), sum_three_split p (fun i => f (u i)),
            hrest (fun i => f (u i))]
        linarith
      obtain ⟨u₁, u₂, t, h1, h2, h3, h4, h5, hmean, hval⟩ :=
        ih (k - 1) (by omega) (S.erase r) hcard' p' u f
          (fun i hi => hp'0 i (Finset.mem_of_mem_erase hi))
          (fun i hi => hu i (Finset.mem_of_mem_erase hi)) hsum_er
      exact ⟨u₁, u₂, t, h1, h2, h3, h4, h5, hmean.trans hsumu_eq, le_trans hsumf_le hval⟩
    by_cases hf : f (u b) ≤ (1 - θ) * f (u a) + θ * f (u c)
    · -- Push all weight from b onto a (1-θ) and c (θ)
      let p' : α → ℝ := fun i =>
        if i = a then p a + (1 - θ) * p b
        else if i = b then 0
        else if i = c then p c + θ * p b
        else p i
      have hpa' : p' a = p a + (1 - θ) * p b := by simp [p']
      have hpb' : p' b = 0 := by simp [p', hab.symm]
      have hpc' : p' c = p c + θ * p b := by simp [p', hac.symm, hbc.symm]
      apply shift_reduce b (Or.inr (Or.inl rfl)) p' hpb'
      · intro i hi
        dsimp only [p']
        split_ifs
        · nlinarith [hp a haS, hp b hbS]
        · exact le_rfl
        · nlinarith [hp c hcS, hp b hbS]
        · exact hp i hi
      · intro i hi
        have hic : i ≠ c := Finset.ne_of_mem_erase hi
        have hib : i ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
        simp [p', hia, hib, hic]
      · rw [hpa', hpb', hpc']; ring
      · rw [hpa', hpb', hpc']
        have : (p a + (1 - θ) * p b) * u a + 0 * u b + (p c + θ * p b) * u c =
            p a * u a + p b * ((1 - θ) * u a + θ * u c) + p c * u c := by ring
        rw [this, hub_eq]
      · rw [hpa', hpb', hpc']
        nlinarith [hp b hbS]
    · -- Push δ = min(p a / (1 - θ), p c / θ) from a, c into b
      push Not at hf
      by_cases hcmp : p a * θ ≤ p c * (1 - θ)
      · -- Eliminate a: δ = p a / (1 - θ)
        set δ := p a / (1 - θ)
        have hδ_pos : 0 < δ := div_pos (hp_pos a haS) h1mθ
        have hδ1 : (1 - θ) * δ = p a := mul_div_cancel₀ (p a) (ne_of_gt h1mθ)
        have hδc : θ * δ ≤ p c := by
          have : θ * δ * (1 - θ) = p a * θ := by
            calc θ * δ * (1 - θ) = ((1 - θ) * δ) * θ := by ring
              _ = p a * θ := by rw [hδ1]
          nlinarith
        let p' : α → ℝ := fun i =>
          if i = a then 0
          else if i = b then p b + δ
          else if i = c then p c - θ * δ
          else p i
        have hpa' : p' a = 0 := by simp [p']
        have hpb' : p' b = p b + δ := by simp [p', hab.symm]
        have hpc' : p' c = p c - θ * δ := by simp [p', hac.symm, hbc.symm]
        apply shift_reduce a (Or.inl rfl) p' hpa'
        · intro i hi
          dsimp only [p']
          split_ifs
          · exact le_rfl
          · linarith [hp b hbS]
          · linarith
          · exact hp i hi
        · intro i hi
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          have hib : i ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
          simp [p', hia, hib, hic]
        · rw [hpa', hpb', hpc']; linarith
        · rw [hpa', hpb', hpc']
          have h1 : 0 * u a + (p b + δ) * u b + (p c - θ * δ) * u c -
              (p a * u a + p b * u b + p c * u c) =
              δ * (u b - ((1 - θ) * u a + θ * u c)) + ((1 - θ) * δ - p a) * u a := by ring
          rw [hub_eq, hδ1] at h1
          linarith
        · rw [hpa', hpb', hpc']
          have h1 : 0 * f (u a) + (p b + δ) * f (u b) + (p c - θ * δ) * f (u c) -
              (p a * f (u a) + p b * f (u b) + p c * f (u c)) =
              δ * (f (u b) - ((1 - θ) * f (u a) + θ * f (u c))) +
              ((1 - θ) * δ - p a) * f (u a) := by ring
          rw [hδ1] at h1
          nlinarith
      · -- Eliminate c: δ = p c / θ
        push Not at hcmp
        set δ := p c / θ
        have hδ_pos : 0 < δ := div_pos (hp_pos c hcS) hθ0
        have hδ2 : θ * δ = p c := mul_div_cancel₀ (p c) (ne_of_gt hθ0)
        have hδa : (1 - θ) * δ ≤ p a := by
          have : (1 - θ) * δ * θ = p c * (1 - θ) := by
            calc (1 - θ) * δ * θ = (θ * δ) * (1 - θ) := by ring
              _ = p c * (1 - θ) := by rw [hδ2]
          nlinarith
        let p' : α → ℝ := fun i =>
          if i = a then p a - (1 - θ) * δ
          else if i = b then p b + δ
          else if i = c then 0
          else p i
        have hpa' : p' a = p a - (1 - θ) * δ := by simp [p']
        have hpb' : p' b = p b + δ := by simp [p', hab.symm]
        have hpc' : p' c = 0 := by simp [p', hac.symm, hbc.symm]
        apply shift_reduce c (Or.inr (Or.inr rfl)) p' hpc'
        · intro i hi
          dsimp only [p']
          split_ifs
          · linarith
          · linarith [hp b hbS]
          · exact le_rfl
          · exact hp i hi
        · intro i hi
          have hic : i ≠ c := Finset.ne_of_mem_erase hi
          have hib : i ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
          simp [p', hia, hib, hic]
        · rw [hpa', hpb', hpc']; linarith
        · rw [hpa', hpb', hpc']
          have h1 : (p a - (1 - θ) * δ) * u a + (p b + δ) * u b + 0 * u c -
              (p a * u a + p b * u b + p c * u c) =
              δ * (u b - ((1 - θ) * u a + θ * u c)) + (θ * δ - p c) * u c := by ring
          rw [hub_eq, hδ2] at h1
          linarith
        · rw [hpa', hpb', hpc']
          have h1 : (p a - (1 - θ) * δ) * f (u a) + (p b + δ) * f (u b) + 0 * f (u c) -
              (p a * f (u a) + p b * f (u b) + p c * f (u c)) =
              δ * (f (u b) - ((1 - θ) * f (u a) + θ * f (u c))) +
              (θ * δ - p c) * f (u c) := by ring
          rw [hδ2] at h1
          nlinarith

set_option maxHeartbeats 800000 in
/-- Core 2-point Trybula / BSTT inequality (6 monotone cases + exact SOS identity). -/
lemma two_point_trybula {u₁ u₂ v₁ v₂ p q : ℝ}
    (hu1 : 0 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu2 : u₂ ≤ 1)
    (hv1 : 0 ≤ v₁) (hv12 : v₁ ≤ v₂) (hv2 : v₂ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let γ := p * u₁ + (1 - p) * u₂
    let β := q * v₁ + (1 - q) * v₂
    let α := (if u₁ + v₁ ≤ 1 then p * q else 0) +
             (if u₁ + v₂ ≤ 1 then p * (1 - q) else 0) +
             (if u₂ + v₁ ≤ 1 then (1 - p) * q else 0) +
             (if u₂ + v₂ ≤ 1 then (1 - p) * (1 - q) else 0)
    α + β * γ ≤ 1 ∨ β + γ * α ≤ 1 ∨ γ + α * β ≤ 1 := by
  intro γ β α
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; nlinarith
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; nlinarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; nlinarith
  have hβ1 : β ≤ 1 := by dsimp only [β]; nlinarith
  by_cases h11 : u₁ + v₁ ≤ 1 <;>
  by_cases h12 : u₁ + v₂ ≤ 1 <;>
  by_cases h21 : u₂ + v₁ ≤ 1 <;>
  by_cases h22 : u₂ + v₂ ≤ 1
  · -- Case 5: all 4 pairs ≤ 1, α = 1
    have hα : α = 1 := by simp only [α, if_pos h11, if_pos h12, if_pos h21, if_pos h22]; ring
    right; left; rw [hα]
    dsimp only [β, γ]; nlinarith
  · -- Case 4: (1,1),(1,2),(2,1) ≤ 1, (2,2) > 1
    push Not at h22
    set a := 1 - p
    set b := 1 - q
    have ha0 : 0 ≤ a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hb0 : 0 ≤ b := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hα : α = 1 - a * b := by
      simp only [α, if_pos h11, if_pos h12, if_pos h21, if_neg (not_le.mpr h22), a, b]; ring
    set l1 := 1 - u₂
    set l2 := 1 - v₂
    set l0 := u₂ + v₂ - 1
    have hl1 : 0 ≤ l1 := by linarith
    have hl2 : 0 ≤ l2 := by linarith
    have hl0 : 0 ≤ l0 := by linarith
    have hlsum : l0 + l1 + l2 = 1 := by dsimp only [l0, l1, l2]; ring
    have hγ_le : γ ≤ l0 * a + l2 := by
      have : γ = (1 - a) * u₁ + a * u₂ := by dsimp only [γ, a]; ring
      nlinarith
    have hβ_le : β ≤ l0 * b + l1 := by
      have : β = (1 - b) * v₁ + b * v₂ := by dsimp only [β, b]; ring
      nlinarith
    by_cases hX1 : β + γ * α ≤ 1
    · exact Or.inr (Or.inl hX1)
    by_cases hX2 : γ + α * β ≤ 1
    · exact Or.inr (Or.inr hX2)
    push Not at hX1 hX2
    have hα0 : 0 ≤ α := by rw [hα]; nlinarith
    have h1 : 1 < (l0 * b + l1) + (l0 * a + l2) * (1 - a * b) := by
      rw [hα] at hX1; nlinarith
    have h2 : 1 < (l0 * a + l2) + (1 - a * b) * (l0 * b + l1) := by
      rw [hα] at hX2; nlinarith
    -- From h1: l0*(1-a)*(1 - b*(1+a)) + l2*a*b < 0 -> b*(1+a) > 1 -> 2*b > 1
    have hb_gt : 1 < 2 * b := by
      have hid1 : 1 - ((l0 * b + l1) + (l0 * a + l2) * (1 - a * b)) =
          l0 * (1 - a) * (1 - b * (1 + a)) + l2 * a * b := by
        rw [← hlsum]; ring
      have hneg1 : l0 * (1 - a) * (1 - b * (1 + a)) + l2 * a * b < 0 := by linarith
      have hl2ab : 0 ≤ l2 * a * b := by positivity
      have hprod : l0 * (1 - a) * (1 - b * (1 + a)) < 0 := by linarith
      have hlt : 1 - b * (1 + a) < 0 := by
        by_contra h; push Not at h
        have : 0 ≤ l0 * (1 - a) * (1 - b * (1 + a)) := by positivity
        linarith
      nlinarith only [hlt, ha1, hb0]
    have ha_gt : 1 < 2 * a := by
      have hid2 : 1 - ((l0 * a + l2) + (1 - a * b) * (l0 * b + l1)) =
          l0 * (1 - b) * (1 - a * (1 + b)) + l1 * a * b := by
        rw [← hlsum]; ring
      have hneg2 : l0 * (1 - b) * (1 - a * (1 + b)) + l1 * a * b < 0 := by linarith
      have hl1ab : 0 ≤ l1 * a * b := by positivity
      have hprod : l0 * (1 - b) * (1 - a * (1 + b)) < 0 := by linarith
      have hlt : 1 - a * (1 + b) < 0 := by
        by_contra h; push Not at h
        have : 0 ≤ l0 * (1 - b) * (1 - a * (1 + b)) := by positivity
        linarith
      nlinarith only [hlt, hb1, ha0]
    -- Exact SOS identity: ab - (l0*a + l2)*(l0*b + l1) ≥ 0
    left
    have hsos : a * b - (l0 * a + l2) * (l0 * b + l1) =
        a * b * (l1 - l2) ^ 2 + l0 * l1 * a * (2 * b - 1) +
        l0 * l2 * b * (2 * a - 1) + l1 * l2 * (4 * a * b - 1) := by
      have hid : a * b * (l0 + l1 + l2) ^ 2 - (l0 * a + l2) * (l0 * b + l1) =
          a * b * (l1 - l2) ^ 2 + l0 * l1 * a * (2 * b - 1) +
          l0 * l2 * b * (2 * a - 1) + l1 * l2 * (4 * a * b - 1) := by ring
      rw [hlsum, one_pow, mul_one] at hid
      exact hid
    have h4ab : 0 ≤ 4 * a * b - 1 := by nlinarith only [ha_gt, hb_gt]
    have hge : 0 ≤ a * b - (l0 * a + l2) * (l0 * b + l1) := by
      rw [hsos]
      have t1 : 0 ≤ a * b * (l1 - l2) ^ 2 := by positivity
      have t2 : 0 ≤ l0 * l1 * a * (2 * b - 1) := by
        have : 0 ≤ 2 * b - 1 := by linarith
        positivity
      have t3 : 0 ≤ l0 * l2 * b * (2 * a - 1) := by
        have : 0 ≤ 2 * a - 1 := by linarith
        positivity
      have t4 : 0 ≤ l1 * l2 * (4 * a * b - 1) := by positivity
      linarith
    rw [hα]
    have hprod_le : β * γ ≤ (l0 * b + l1) * (l0 * a + l2) := by
      have h1' : 0 ≤ l0 * a + l2 := by positivity
      nlinarith only [hβ_le, hγ_le, hβ0, hγ0, h1']
    linarith
  · -- impossible: h22 ∧ ¬h21
    linarith
  · -- Case 2: (1,1),(1,2) ≤ 1; (2,1),(2,2) > 1 -> α = p
    have hα : α = p := by simp only [α, if_pos h11, if_pos h12, if_neg h21, if_neg h22]; ring
    right; right; rw [hα]
    have h1 : u₁ ≤ 1 - β := by
      have hid : 1 - β - u₁ = q * (1 - u₁ - v₁) + (1 - q) * (1 - u₁ - v₂) := by dsimp only [β]; ring
      have : 0 ≤ q * (1 - u₁ - v₁) := mul_nonneg hq0 (by linarith)
      have : 0 ≤ (1 - q) * (1 - u₁ - v₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hid2 : 1 - (γ + p * β) = p * (1 - β - u₁) + (1 - p) * (1 - u₂) := by dsimp only [γ]; ring
    have : 0 ≤ p * (1 - β - u₁) := mul_nonneg hp0 (by linarith)
    have : 0 ≤ (1 - p) * (1 - u₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- impossible: h22 ∧ ¬h12
    linarith
  · -- Case 3: (1,1),(2,1) ≤ 1; (1,2),(2,2) > 1 -> α = q
    have hα : α = q := by simp only [α, if_pos h11, if_neg h12, if_pos h21, if_neg h22]; ring
    right; left; rw [hα]
    have h1 : v₁ ≤ 1 - γ := by
      have hid : 1 - γ - v₁ = p * (1 - u₁ - v₁) + (1 - p) * (1 - u₂ - v₁) := by dsimp only [γ]; ring
      have : 0 ≤ p * (1 - u₁ - v₁) := mul_nonneg hp0 (by linarith)
      have : 0 ≤ (1 - p) * (1 - u₂ - v₁) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hid2 : 1 - (β + γ * q) = q * (1 - γ - v₁) + (1 - q) * (1 - v₂) := by dsimp only [β]; ring
    have : 0 ≤ q * (1 - γ - v₁) := mul_nonneg hq0 (by linarith)
    have : 0 ≤ (1 - q) * (1 - v₂) := mul_nonneg (by linarith) (by linarith)
    linarith
  · -- impossible: h22 ∧ ¬h12
    linarith
  · -- Case 1: only (1,1) ≤ 1 -> α = p * q
    have hα : α = p * q := by simp only [α, if_pos h11, if_neg h12, if_neg h21, if_neg h22]; ring
    have hγ_le : γ ≤ 1 - p * (1 - u₁) := by
      have hid : 1 - p * (1 - u₁) - γ = (1 - p) * (1 - u₂) := by dsimp only [γ]; ring
      have : 0 ≤ (1 - p) * (1 - u₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hβ_le : β ≤ 1 - q * u₁ := by
      have hid : 1 - q * u₁ - β = q * (1 - u₁ - v₁) + (1 - q) * (1 - v₂) := by dsimp only [β]; ring
      have : 0 ≤ q * (1 - u₁ - v₁) := mul_nonneg hq0 (by linarith)
      have : 0 ≤ (1 - q) * (1 - v₂) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
    by_cases hx : p ≤ u₁ * (1 + p)
    · right; left; rw [hα]
      have h1 : β + γ * (p * q) ≤ (1 - q * u₁) + (1 - p * (1 - u₁)) * (p * q) :=
        add_le_add hβ_le (mul_le_mul_of_nonneg_right hγ_le hpq0)
      have hid : (1 - q * u₁) + (1 - p * (1 - u₁)) * (p * q) - 1 =
          q * (1 - p) * (p - u₁ * (1 + p)) := by ring
      have hle : q * (1 - p) * (p - u₁ * (1 + p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq0 (by linarith)) (by linarith)
      linarith
    · push Not at hx
      right; right; rw [hα]
      have hu_half : 2 * u₁ ≤ 1 := by
        have hdiff : 1 - 2 * u₁ - (p - u₁ * (1 + p)) = (1 - p) * (1 - u₁) := by ring
        have hnn : 0 ≤ (1 - p) * (1 - u₁) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h1 : γ + (p * q) * β ≤ (1 - p * (1 - u₁)) + (p * q) * (1 - q * u₁) :=
        add_le_add hγ_le (mul_le_mul_of_nonneg_left hβ_le hpq0)
      have hid : (1 - p * (1 - u₁)) + (p * q) * (1 - q * u₁) - 1 =
          p * (1 - q) * (u₁ * (1 + q) - 1) := by ring
      have hfac : u₁ * (1 + q) - 1 ≤ 0 := by
        have : u₁ * (1 + q) ≤ u₁ * 2 := mul_le_mul_of_nonneg_left (by linarith) hu1
        linarith
      have hle : p * (1 - q) * (u₁ * (1 + q) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0 (by linarith)) hfac
      linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · -- Case 0: none ≤ 1 -> α = 0
    have hα : α = 0 := by simp only [α, if_neg h11, if_neg h12, if_neg h21, if_neg h22]; ring
    left; rw [hα]
    have : β * γ ≤ 1 := by
      calc β * γ ≤ 1 * 1 := mul_le_mul hβ1 hγ1 hγ0 zero_le_one
        _ = 1 := one_mul 1
    linarith

/-- Independent finite `[0, 1]` random variable Trybula / BSTT bound. -/
lemma indep_rv_trybula {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β)
    (p u : α → ℝ) (q v : β → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hu : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) (hpsum : ∑ i ∈ S, p i = 1)
    (hq : ∀ j ∈ T, 0 ≤ q j) (hv : ∀ j ∈ T, 0 ≤ v j ∧ v j ≤ 1) (hqsum : ∑ j ∈ T, q j = 1) :
    let γ := ∑ i ∈ S, p i * u i
    let βv := ∑ j ∈ T, q j * v j
    let αv := ∑ i ∈ S, ∑ j ∈ T, if u i + v j ≤ 1 then p i * q j else 0
    αv + βv * γ ≤ 1 ∨ βv + γ * αv ≤ 1 ∨ γ + αv * βv ≤ 1 := by
  intro γ βv αv
  -- Step 1: reduce U to 2-point support
  let f : ℝ → ℝ := fun x => ∑ j ∈ T, if x + v j ≤ 1 then q j else 0
  have hα_eq : αv = ∑ i ∈ S, p i * f (u i) := by
    dsimp only [αv, f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  obtain ⟨u₁, u₂, tp, hu1, hu12, hu2, htp0, htp1, hγ_eq, hα_le1⟩ :=
    two_point_support_reduction S.card S rfl p u f hp hu hpsum
  -- Step 2: reduce V to 2-point support
  let g : ℝ → ℝ := fun y =>
    (if u₁ + y ≤ 1 then tp else 0) + (if u₂ + y ≤ 1 then 1 - tp else 0)
  have hstep1_eq : tp * f u₁ + (1 - tp) * f u₂ = ∑ j ∈ T, q j * g (v j) := by
    dsimp only [f, g]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  obtain ⟨v₁, v₂, tq, hv1, hv12, hv2, htq0, htq1, hβ_eq, hα_le2⟩ :=
    two_point_support_reduction T.card T rfl q v g hq hv hqsum
  have hα_le : αv ≤
      (if u₁ + v₁ ≤ 1 then tp * tq else 0) +
      (if u₁ + v₂ ≤ 1 then tp * (1 - tq) else 0) +
      (if u₂ + v₁ ≤ 1 then (1 - tp) * tq else 0) +
      (if u₂ + v₂ ≤ 1 then (1 - tp) * (1 - tq) else 0) := by
    have h2 : tq * g v₁ + (1 - tq) * g v₂ =
        (if u₁ + v₁ ≤ 1 then tp * tq else 0) +
        (if u₁ + v₂ ≤ 1 then tp * (1 - tq) else 0) +
        (if u₂ + v₁ ≤ 1 then (1 - tp) * tq else 0) +
        (if u₂ + v₂ ≤ 1 then (1 - tp) * (1 - tq) else 0) := by
      dsimp only [g]; split_ifs <;> ring
    linarith
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hu i hi).1
  have hβ0 : 0 ≤ βv := Finset.sum_nonneg fun j hj => mul_nonneg (hq j hj) (hv j hj).1
  have hmain := two_point_trybula hu1 hu12 hu2 hv1 hv12 hv2 htp0 htp1 htq0 htq1
  dsimp only at hmain
  rw [hγ_eq, hβ_eq] at hmain
  rcases hmain with h | h | h
  · left; linarith
  · right; left; nlinarith
  · right; right; nlinarith

/-- Universal 3-partite triangle-free density bound:
    for any finite triangle-free 3-partite weighted graph `(P₀, P₁, P₂)`,
    `min(d01 + d12*d20, d12 + d20*d01, d20 + d01*d12) ≤ 1`. -/
theorem tripartite_tf_trybula {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (htf : ∀ x y z, adj x y → adj y z → ¬ adj x z)
    (P₀ P₁ P₂ : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    let a₀ := ∑ x ∈ P₀, w x
    let a₁ := ∑ y ∈ P₁, w y
    let a₂ := ∑ z ∈ P₂, w z
    let d01 := (∑ x ∈ P₀, ∑ y ∈ P₁, if adj x y then w x * w y else 0) / (a₀ * a₁)
    let d12 := (∑ y ∈ P₁, ∑ z ∈ P₂, if adj y z then w y * w z else 0) / (a₁ * a₂)
    let d20 := (∑ z ∈ P₂, ∑ x ∈ P₀, if adj x z then w z * w x else 0) / (a₂ * a₀)
    0 ≤ d01 ∧ d01 ≤ 1 ∧ 0 ≤ d12 ∧ d12 ≤ 1 ∧ 0 ≤ d20 ∧ d20 ≤ 1 ∧
    (d01 + d12 * d20 ≤ 1 ∨ d12 + d20 * d01 ≤ 1 ∨ d20 + d01 * d12 ≤ 1) := by
  intro a₀ a₁ a₂ d01 d12 d20
  have ha0 : 0 ≤ a₀ := Finset.sum_nonneg fun x _ => hw x
  have ha1 : 0 ≤ a₁ := Finset.sum_nonneg fun y _ => hw y
  have ha2 : 0 ≤ a₂ := Finset.sum_nonneg fun z _ => hw z
  -- Helper: edge density in [0, 1]
  have hd_bounds : ∀ (A B : Finset V) (R : V → V → Prop) [DecidableRel R],
      0 ≤ (∑ x ∈ A, ∑ y ∈ B, if R x y then w x * w y else 0) / ((∑ x ∈ A, w x) * (∑ y ∈ B, w y)) ∧
      (∑ x ∈ A, ∑ y ∈ B, if R x y then w x * w y else 0) / ((∑ x ∈ A, w x) * (∑ y ∈ B, w y)) ≤ 1 := by
    intro A B R _
    have hA : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg fun x _ => hw x
    have hB : 0 ≤ ∑ y ∈ B, w y := Finset.sum_nonneg fun y _ => hw y
    have hnum0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ B, if R x y then w x * w y else 0 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact mul_nonneg (hw x) (hw y)
        · exact le_rfl
    have hnum_le : (∑ x ∈ A, ∑ y ∈ B, if R x y then w x * w y else 0) ≤
        (∑ x ∈ A, w x) * (∑ y ∈ B, w y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hw x) (hw y)
    refine ⟨div_nonneg hnum0 (mul_nonneg hA hB), ?_⟩
    by_cases hden : (∑ x ∈ A, w x) * (∑ y ∈ B, w y) = 0
    · rw [hden, div_zero]; norm_num
    · have hden_pos : 0 < (∑ x ∈ A, w x) * (∑ y ∈ B, w y) :=
        lt_of_le_of_ne (mul_nonneg hA hB) (Ne.symm hden)
      exact (div_le_one hden_pos).mpr hnum_le
  have hd01 := hd_bounds P₀ P₁ adj
  have hd12 := hd_bounds P₁ P₂ adj
  have hd20 := hd_bounds P₂ P₀ (fun z x => adj x z)
  refine ⟨hd01.1, hd01.2, hd12.1, hd12.2, hd20.1, hd20.2, ?_⟩
  by_cases h0 : a₀ = 0
  · left; have h1 : d01 = 0 := by simp [d01, h0]
    have h2 : d20 = 0 := by simp [d20, h0]
    rw [h1, h2]; norm_num
  by_cases h1 : a₁ = 0
  · left; have h1' : d01 = 0 := by simp [d01, h1]
    have h2' : d12 = 0 := by simp [d12, h1]
    rw [h1', h2']; norm_num
  by_cases h2 : a₂ = 0
  · right; left; have h1' : d12 = 0 := by simp [d12, h2]
    have h2' : d20 = 0 := by simp [d20, h2]
    rw [h1', h2']; norm_num
  have ha0_pos : 0 < a₀ := lt_of_le_of_ne ha0 (Ne.symm h0)
  have ha1_pos : 0 < a₁ := lt_of_le_of_ne ha1 (Ne.symm h1)
  have ha2_pos : 0 < a₂ := lt_of_le_of_ne ha2 (Ne.symm h2)
  let p : V → ℝ := fun x => w x / a₀
  let q : V → ℝ := fun y => w y / a₁
  let r : V → ℝ := fun z => w z / a₂
  let U : V → ℝ := fun x => ∑ z ∈ P₂, if adj x z then r z else 0
  let Vv : V → ℝ := fun y => ∑ z ∈ P₂, if adj y z then r z else 0
  have hp : ∀ x ∈ P₀, 0 ≤ p x := fun x _ => div_nonneg (hw x) (le_of_lt ha0_pos)
  have hq : ∀ y ∈ P₁, 0 ≤ q y := fun y _ => div_nonneg (hw y) (le_of_lt ha1_pos)
  have hr : ∀ z ∈ P₂, 0 ≤ r z := fun z _ => div_nonneg (hw z) (le_of_lt ha2_pos)
  have hpsum : ∑ x ∈ P₀, p x = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt ha0_pos)
  have hqsum : ∑ y ∈ P₁, q y = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self (ne_of_gt ha1_pos)
  have hrsum : ∑ z ∈ P₂, r z = 1 := by
    simp only [r, ← Finset.sum_div]; exact div_self (ne_of_gt ha2_pos)
  have hU : ∀ x ∈ P₀, 0 ≤ U x ∧ U x ≤ 1 := by
    intro x _
    refine ⟨Finset.sum_nonneg fun z hz => by split_ifs; exacts [hr z hz, le_rfl], ?_⟩
    rw [← hrsum]
    exact Finset.sum_le_sum fun z hz => by split_ifs; exacts [le_rfl, hr z hz]
  have hV : ∀ y ∈ P₁, 0 ≤ Vv y ∧ Vv y ≤ 1 := by
    intro y _
    refine ⟨Finset.sum_nonneg fun z hz => by split_ifs; exacts [hr z hz, le_rfl], ?_⟩
    rw [← hrsum]
    exact Finset.sum_le_sum fun z hz => by split_ifs; exacts [le_rfl, hr z hz]
  -- Triangle-freeness: adj x y → U x + Vv y ≤ 1
  have hUV_le : ∀ x y, adj x y → U x + Vv y ≤ 1 := by
    intro x y hxy
    dsimp only [U, Vv]
    rw [← Finset.sum_add_distrib, ← hrsum]
    refine Finset.sum_le_sum fun z hz => ?_
    by_cases hxz : adj x z <;> by_cases hyz : adj y z
    · exact absurd hxz (htf x y z hxy hyz)
    · simp [hxz, hyz]
    · simp [hxz, hyz]
    · simp [hxz, hyz, hr z hz]
  -- Exact expectations: E[U] = d20, E[Vv] = d12, d01 ≤ Pr[U + Vv ≤ 1]
  have hEU : ∑ x ∈ P₀, p x * U x = d20 := by
    dsimp only [p, U, r, d20]
    have h1 : (∑ x ∈ P₀, w x / a₀ * ∑ z ∈ P₂, if adj x z then w z / a₂ else 0) =
        (∑ x ∈ P₀, ∑ z ∈ P₂, if adj x z then w z * w x else 0) / (a₂ * a₀) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [h1, Finset.sum_comm]
  have hEV : ∑ y ∈ P₁, q y * Vv y = d12 := by
    dsimp only [q, Vv, r, d12]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hd01_le : d01 ≤ ∑ x ∈ P₀, ∑ y ∈ P₁, if U x + Vv y ≤ 1 then p x * q y else 0 := by
    have heq : d01 = ∑ x ∈ P₀, ∑ y ∈ P₁, if adj x y then p x * q y else 0 := by
      dsimp only [d01, p, q]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [heq]
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    by_cases hxy : adj x y
    · rw [if_pos hxy, if_pos (hUV_le x y hxy)]
    · rw [if_neg hxy]
      split_ifs
      · exact mul_nonneg (hp x hx) (hq y hy)
      · exact le_rfl
  have hmain := indep_rv_trybula P₀ P₁ p U q Vv hp hU hpsum hq hV hqsum
  dsimp only at hmain
  rw [hEU, hEV] at hmain
  rcases hmain with h | h | h
  · left; linarith
  · right; left; nlinarith
  · right; right; nlinarith

/- ### Part 2: 11-Variable Quotient Sparse-Half Dispatch (`H1` and `H2`) -/

private lemma quotient_sparse_half (h1 : H1) (h2 : H2) (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ)
    (hw0 : ∀ u, 0 ≤ w u)
    (hwsum : ∑ u, w u = 1)
    (hG : w 0 + w 1 + w 2 ≤ 1 / 2)
    (hb0_le_b1 : w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6)
    (hI_B1 : w 3 + w 4 + w 5 + w 6 < 2 / 5)
    (hI_B0 : w 7 + w 8 + w 9 + w 10 < 2 / 5)
    (hI_0x : w 0 + w 4 + w 5 + w 6 < 2 / 5)
    (hI_1x : w 1 + w 3 + w 5 + w 6 < 2 / 5)
    (hI_2x : w 2 + w 3 + w 4 + w 6 < 2 / 5)
    (hI_0y : w 0 + w 8 + w 9 + w 10 < 2 / 5)
    (hI_1y : w 1 + w 7 + w 9 + w 10 < 2 / 5)
    (hI_2y : w 2 + w 7 + w 8 + w 10 < 2 / 5)
    (hI_10 : w 1 + w 3 + w 7 < 2 / 5)
    (hI_20 : w 2 + w 3 + w 7 < 2 / 5)
    (hI_01 : w 0 + w 4 + w 8 < 2 / 5)
    (hI_21 : w 2 + w 4 + w 8 < 2 / 5)
    (hI_02 : w 0 + w 5 + w 9 < 2 / 5)
    (hI_12 : w 1 + w 5 + w 9 < 2 / 5)
    (hd01 : 0 ≤ d01 ∧ d01 ≤ 1)
    (hd12 : 0 ≤ d12 ∧ d12 ≤ 1)
    (hd20 : 0 ≤ d20 ∧ d20 ≤ 1)
    (htryb : d01 + d12 * d20 ≤ 1) :
    ∃ s : Fin 11 → ℝ,
      (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧
      (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1 := by
  by_cases hG3 : w 0 + w 1 + w 2 ≤ 1 / 3
  · exact h1 w d01 d12 d20 hw0 hwsum hG3 hb0_le_b1
      hI_B1 hI_B0 hI_0x hI_1x hI_2x hI_0y hI_1y hI_2y
      hI_10 hI_20 hI_01 hI_21 hI_02 hI_12 hd01.1 hd01.2 hd12.1 hd12.2 hd20.1 hd20.2 htryb
  · exact h2 w d01 d12 d20 hw0 hwsum (lt_of_not_ge hG3) hG hb0_le_b1
      hI_B1 hI_B0 hI_0x hI_1x hI_2x hI_0y hI_1y hI_2y
      hI_10 hI_20 hI_01 hI_21 hI_02 hI_12 hd01.1 hd01.2 hd12.1 hd12.2 hd20.1 hd20.2 htryb

/-- Cyclic-symmetric wrapper removing the WLOG assumption `d01 + d12 * d20 ≤ 1`. -/
private lemma quotient_sparse_half_symm (h1 : H1) (h2 : H2) (w : Fin 11 → ℝ) (d01 d12 d20 : ℝ)
    (hw0 : ∀ u, 0 ≤ w u) (hwsum : ∑ u, w u = 1)
    (hG : w 0 + w 1 + w 2 ≤ 1 / 2)
    (hb0_le_b1 : w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6)
    (hI_B1 : w 3 + w 4 + w 5 + w 6 < 2 / 5)
    (hI_B0 : w 7 + w 8 + w 9 + w 10 < 2 / 5)
    (hI_0x : w 0 + w 4 + w 5 + w 6 < 2 / 5)
    (hI_1x : w 1 + w 3 + w 5 + w 6 < 2 / 5)
    (hI_2x : w 2 + w 3 + w 4 + w 6 < 2 / 5)
    (hI_0y : w 0 + w 8 + w 9 + w 10 < 2 / 5)
    (hI_1y : w 1 + w 7 + w 9 + w 10 < 2 / 5)
    (hI_2y : w 2 + w 7 + w 8 + w 10 < 2 / 5)
    (hI_10 : w 1 + w 3 + w 7 < 2 / 5)
    (hI_20 : w 2 + w 3 + w 7 < 2 / 5)
    (hI_01 : w 0 + w 4 + w 8 < 2 / 5)
    (hI_21 : w 2 + w 4 + w 8 < 2 / 5)
    (hI_02 : w 0 + w 5 + w 9 < 2 / 5)
    (hI_12 : w 1 + w 5 + w 9 < 2 / 5)
    (hd01 : 0 ≤ d01 ∧ d01 ≤ 1) (hd12 : 0 ≤ d12 ∧ d12 ≤ 1) (hd20 : 0 ≤ d20 ∧ d20 ≤ 1)
    (htryb : d01 + d12 * d20 ≤ 1 ∨ d12 + d20 * d01 ≤ 1 ∨ d20 + d01 * d12 ≤ 1) :
    ∃ s : Fin 11 → ℝ,
      (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧
      (∑ u, s u) = 1 / 2 ∧
      50 * (d01 * s 0 * s 1 + d12 * s 1 * s 2 + d20 * s 2 * s 0 +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1 := by
  rcases htryb with h | h | h
  · exact quotient_sparse_half h1 h2 w d01 d12 d20 hw0 hwsum hG hb0_le_b1
      hI_B1 hI_B0 hI_0x hI_1x hI_2x hI_0y hI_1y hI_2y
      hI_10 hI_20 hI_01 hI_21 hI_02 hI_12 hd01 hd12 hd20 h
  · -- Cyclic shift (0,1,2) ↦ (1,2,0): d' = (d12, d20, d01)
    let rot : Fin 11 → Fin 11 := fun u => match u.val with
      | 0 => 1 | 1 => 2 | 2 => 0
      | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 6
      | 7 => 8 | 8 => 9 | 9 => 7 | _ => 10
    let rotInv : Fin 11 → Fin 11 := fun u => match u.val with
      | 0 => 2 | 1 => 0 | 2 => 1
      | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 6
      | 7 => 9 | 8 => 7 | 9 => 8 | _ => 10
    have hr0 : rot 0 = 1 := rfl; have hr1 : rot 1 = 2 := rfl; have hr2 : rot 2 = 0 := rfl
    have hr3 : rot 3 = 4 := rfl; have hr4 : rot 4 = 5 := rfl; have hr5 : rot 5 = 3 := rfl
    have hr6 : rot 6 = 6 := rfl; have hr7 : rot 7 = 8 := rfl; have hr8 : rot 8 = 9 := rfl
    have hr9 : rot 9 = 7 := rfl; have hr10 : rot 10 = 10 := rfl
    have hi0 : rotInv 0 = 2 := rfl; have hi1 : rotInv 1 = 0 := rfl; have hi2 : rotInv 2 = 1 := rfl
    have hi3 : rotInv 3 = 5 := rfl; have hi4 : rotInv 4 = 3 := rfl; have hi5 : rotInv 5 = 4 := rfl
    have hi6 : rotInv 6 = 6 := rfl; have hi7 : rotInv 7 = 9 := rfl; have hi8 : rotInv 8 = 7 := rfl
    have hi9 : rotInv 9 = 8 := rfl; have hi10 : rotInv 10 = 10 := rfl
    let w' : Fin 11 → ℝ := fun u => w (rot u)
    have hrot_inv : Function.LeftInverse rotInv rot ∧ Function.RightInverse rotInv rot := by
      constructor <;> intro u <;> fin_cases u <;> rfl
    have hw'sum : ∑ u, w' u = 1 :=
      (Equiv.sum_comp (⟨rot, rotInv, hrot_inv.1, hrot_inv.2⟩ : Fin 11 ≃ Fin 11) w).trans hwsum
    obtain ⟨s', hs'01, hs'sum, hs'q⟩ :=
      quotient_sparse_half h1 h2 w' d12 d20 d01
        (fun u => hw0 (rot u)) hw'sum
        (by dsimp only [w']; rw [hr0, hr1, hr2]; linarith)
        (by dsimp only [w']; rw [hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr3, hr4, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr7, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr0, hr4, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr1, hr3, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr2, hr3, hr4, hr6]; linarith)
        (by dsimp only [w']; rw [hr0, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr1, hr7, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr2, hr7, hr8, hr10]; linarith)
        (by dsimp only [w']; rw [hr1, hr3, hr7]; linarith)
        (by dsimp only [w']; rw [hr2, hr3, hr7]; linarith)
        (by dsimp only [w']; rw [hr0, hr4, hr8]; linarith)
        (by dsimp only [w']; rw [hr2, hr4, hr8]; linarith)
        (by dsimp only [w']; rw [hr0, hr5, hr9]; linarith)
        (by dsimp only [w']; rw [hr1, hr5, hr9]; linarith)
        hd12 hd20 hd01 h
    refine ⟨fun u => s' (rotInv u), ?_, ?_, ?_⟩
    · intro u
      have hu := hs'01 (rotInv u)
      dsimp only [w'] at hu
      rwa [hrot_inv.2 u] at hu
    · exact (Equiv.sum_comp (⟨rotInv, rot, hrot_inv.2, hrot_inv.1⟩ : Fin 11 ≃ Fin 11) s').trans hs'sum
    · have hqeq : d01 * s' (rotInv 0) * s' (rotInv 1) + d12 * s' (rotInv 1) * s' (rotInv 2) +
          d20 * s' (rotInv 2) * s' (rotInv 0) + s' (rotInv 0) * (s' (rotInv 3) + s' (rotInv 7)) +
          s' (rotInv 1) * (s' (rotInv 4) + s' (rotInv 8)) + s' (rotInv 2) * (s' (rotInv 5) + s' (rotInv 9)) +
          (s' (rotInv 3) + s' (rotInv 4) + s' (rotInv 5) + s' (rotInv 6)) *
            (s' (rotInv 7) + s' (rotInv 8) + s' (rotInv 9) + s' (rotInv 10)) -
          (s' (rotInv 3) * s' (rotInv 7) + s' (rotInv 4) * s' (rotInv 8) + s' (rotInv 5) * s' (rotInv 9)) =
          d12 * s' 0 * s' 1 + d20 * s' 1 * s' 2 + d01 * s' 2 * s' 0 +
          s' 0 * (s' 3 + s' 7) + s' 1 * (s' 4 + s' 8) + s' 2 * (s' 5 + s' 9) +
          (s' 3 + s' 4 + s' 5 + s' 6) * (s' 7 + s' 8 + s' 9 + s' 10) -
          (s' 3 * s' 7 + s' 4 * s' 8 + s' 5 * s' 9) := by
        rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10]; ring
      rw [hqeq]; exact hs'q
  · -- Inverse cyclic shift (0,1,2) ↦ (2,0,1): d' = (d20, d01, d12)
    let rot : Fin 11 → Fin 11 := fun u => match u.val with
      | 0 => 2 | 1 => 0 | 2 => 1
      | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 6
      | 7 => 9 | 8 => 7 | 9 => 8 | _ => 10
    let rotInv : Fin 11 → Fin 11 := fun u => match u.val with
      | 0 => 1 | 1 => 2 | 2 => 0
      | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 6
      | 7 => 8 | 8 => 9 | 9 => 7 | _ => 10
    have hr0 : rot 0 = 2 := rfl; have hr1 : rot 1 = 0 := rfl; have hr2 : rot 2 = 1 := rfl
    have hr3 : rot 3 = 5 := rfl; have hr4 : rot 4 = 3 := rfl; have hr5 : rot 5 = 4 := rfl
    have hr6 : rot 6 = 6 := rfl; have hr7 : rot 7 = 9 := rfl; have hr8 : rot 8 = 7 := rfl
    have hr9 : rot 9 = 8 := rfl; have hr10 : rot 10 = 10 := rfl
    have hi0 : rotInv 0 = 1 := rfl; have hi1 : rotInv 1 = 2 := rfl; have hi2 : rotInv 2 = 0 := rfl
    have hi3 : rotInv 3 = 4 := rfl; have hi4 : rotInv 4 = 5 := rfl; have hi5 : rotInv 5 = 3 := rfl
    have hi6 : rotInv 6 = 6 := rfl; have hi7 : rotInv 7 = 8 := rfl; have hi8 : rotInv 8 = 9 := rfl
    have hi9 : rotInv 9 = 7 := rfl; have hi10 : rotInv 10 = 10 := rfl
    let w' : Fin 11 → ℝ := fun u => w (rot u)
    have hrot_inv : Function.LeftInverse rotInv rot ∧ Function.RightInverse rotInv rot := by
      constructor <;> intro u <;> fin_cases u <;> rfl
    have hw'sum : ∑ u, w' u = 1 :=
      (Equiv.sum_comp (⟨rot, rotInv, hrot_inv.1, hrot_inv.2⟩ : Fin 11 ≃ Fin 11) w).trans hwsum
    obtain ⟨s', hs'01, hs'sum, hs'q⟩ :=
      quotient_sparse_half h1 h2 w' d20 d01 d12
        (fun u => hw0 (rot u)) hw'sum
        (by dsimp only [w']; rw [hr0, hr1, hr2]; linarith)
        (by dsimp only [w']; rw [hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr3, hr4, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr7, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr0, hr4, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr1, hr3, hr5, hr6]; linarith)
        (by dsimp only [w']; rw [hr2, hr3, hr4, hr6]; linarith)
        (by dsimp only [w']; rw [hr0, hr8, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr1, hr7, hr9, hr10]; linarith)
        (by dsimp only [w']; rw [hr2, hr7, hr8, hr10]; linarith)
        (by dsimp only [w']; rw [hr1, hr3, hr7]; linarith)
        (by dsimp only [w']; rw [hr2, hr3, hr7]; linarith)
        (by dsimp only [w']; rw [hr0, hr4, hr8]; linarith)
        (by dsimp only [w']; rw [hr2, hr4, hr8]; linarith)
        (by dsimp only [w']; rw [hr0, hr5, hr9]; linarith)
        (by dsimp only [w']; rw [hr1, hr5, hr9]; linarith)
        hd20 hd01 hd12 h
    refine ⟨fun u => s' (rotInv u), ?_, ?_, ?_⟩
    · intro u
      have hu := hs'01 (rotInv u)
      dsimp only [w'] at hu
      rwa [hrot_inv.2 u] at hu
    · exact (Equiv.sum_comp (⟨rotInv, rot, hrot_inv.2, hrot_inv.1⟩ : Fin 11 ≃ Fin 11) s').trans hs'sum
    · have hqeq : d01 * s' (rotInv 0) * s' (rotInv 1) + d12 * s' (rotInv 1) * s' (rotInv 2) +
          d20 * s' (rotInv 2) * s' (rotInv 0) + s' (rotInv 0) * (s' (rotInv 3) + s' (rotInv 7)) +
          s' (rotInv 1) * (s' (rotInv 4) + s' (rotInv 8)) + s' (rotInv 2) * (s' (rotInv 5) + s' (rotInv 9)) +
          (s' (rotInv 3) + s' (rotInv 4) + s' (rotInv 5) + s' (rotInv 6)) *
            (s' (rotInv 7) + s' (rotInv 8) + s' (rotInv 9) + s' (rotInv 10)) -
          (s' (rotInv 3) * s' (rotInv 7) + s' (rotInv 4) * s' (rotInv 8) + s' (rotInv 5) * s' (rotInv 9)) =
          d20 * s' 0 * s' 1 + d01 * s' 1 * s' 2 + d12 * s' 2 * s' 0 +
          s' 0 * (s' 3 + s' 7) + s' 1 * (s' 4 + s' 8) + s' 2 * (s' 5 + s' 9) +
          (s' 3 + s' 4 + s' 5 + s' 6) * (s' 7 + s' 8 + s' 9 + s' 10) -
          (s' 3 * s' 7 + s' 4 * s' 8 + s' 5 * s' 9) := by
        rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10]; ring
      rw [hqeq]; exact hs'q

/- ### Part 3: Exact 11-Part Quotient Pullback on `Υᵢ⁰⁰` -/

set_option maxHeartbeats 800000 in
/-- Exact pullback from `quotient_sparse_half_symm` to `Υᵢ⁰⁰`. -/
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 i hi4 adj w hw0 hwsum h01 h34 h16 h47 hB0_le_B1 hG hcore hQ hInd_lt
  have hadj_symm : ∀ x y, adj x y → adj y x :=
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.vega_adj_symm i (by omega)
  have hadj_tf : ∀ x y z, adj x y → adj y z → ¬ adj x z :=
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.vega_adj_tf i (by omega)
  -- Partition Γᵢ into P₀, P₁, P₂
  let P₀ : Finset (Fin (3 * i - 1)) := Finset.univ.filter fun p => p.val < i
  let P₁ : Finset (Fin (3 * i - 1)) := Finset.univ.filter fun p => i ≤ p.val ∧ p.val < 2 * i
  let P₂ : Finset (Fin (3 * i - 1)) := Finset.univ.filter fun p => 2 * i ≤ p.val
  let Q₀ : Finset (Fin (3 * i - 1) ⊕ Fin 8) := P₀.map ⟨Sum.inl, Sum.inl_injective⟩
  let Q₁ : Finset (Fin (3 * i - 1) ⊕ Fin 8) := P₁.map ⟨Sum.inl, Sum.inl_injective⟩
  let Q₂ : Finset (Fin (3 * i - 1) ⊕ Fin 8) := P₂.map ⟨Sum.inl, Sum.inl_injective⟩
  -- Part sums
  let a₀ : ℝ := ∑ p ∈ P₀, w (Sum.inl p)
  let a₁ : ℝ := ∑ p ∈ P₁, w (Sum.inl p)
  let a₂ : ℝ := ∑ p ∈ P₂, w (Sum.inl p)
  have hQ0_sum : ∑ z ∈ Q₀, w z = a₀ := Finset.sum_map _ _ _
  have hQ1_sum : ∑ z ∈ Q₁, w z = a₁ := Finset.sum_map _ _ _
  have hQ2_sum : ∑ z ∈ Q₂, w z = a₂ := Finset.sum_map _ _ _
  have hP_part : ∀ f : Fin (3 * i - 1) → ℝ,
      (∑ p : Fin (3 * i - 1), f p) = (∑ p ∈ P₀, f p) + (∑ p ∈ P₁, f p) + (∑ p ∈ P₂, f p) := by
    intro f
    have hd01 : Disjoint P₀ P₁ := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
    have hd012 : Disjoint (P₀ ∪ P₁) P₂ :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P₀, P₁, P₂] at h1 h2
        omega
    have huniv : P₀ ∪ P₁ ∪ P₂ = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P₀, P₁, P₂]
      omega
    rw [← huniv, Finset.sum_union hd012, Finset.sum_union hd01]
  have ha_sum : a₀ + a₁ + a₂ = ∑ p : Fin (3 * i - 1), w (Sum.inl p) := (hP_part _).symm
  -- 11-vector weights: a0,a1,a2, x0=inr3,x1=inr1,x2=inr5,x6=inr6, y0=inr0,y1=inr4,y2=inr2,y7=inr7
  let w11 : Fin 11 → ℝ := fun u => match u.val with
    | 0 => a₀ | 1 => a₁ | 2 => a₂
    | 3 => w (Sum.inr 3) | 4 => w (Sum.inr 1) | 5 => w (Sum.inr 5) | 6 => w (Sum.inr 6)
    | 7 => w (Sum.inr 0) | 8 => w (Sum.inr 4) | 9 => w (Sum.inr 2) | _ => w (Sum.inr 7)
  have hw11_0 : ∀ u, 0 ≤ w11 u := by
    intro u; fin_cases u
    · exact Finset.sum_nonneg fun p _ => hw0 _
    · exact Finset.sum_nonneg fun p _ => hw0 _
    · exact Finset.sum_nonneg fun p _ => hw0 _
    all_goals exact hw0 _
  have hw11_sum : ∑ u, w11 u = 1 := by
    rw [Fintype.sum_sum_type] at hwsum
    rw [Fin.sum_univ_eight] at hwsum
    have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    have hsum11 : ∑ u : Fin 11, w11 u =
        w11 0 + w11 1 + w11 2 + w11 3 + w11 4 + w11 5 + w11 6 +
        w11 7 + w11 8 + w11 9 + w11 10 := by
      rw [huniv11]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      ring
    rw [hsum11]
    change a₀ + a₁ + a₂ + w (Sum.inr 3) + w (Sum.inr 1) + w (Sum.inr 5) + w (Sum.inr 6) +
        w (Sum.inr 0) + w (Sum.inr 4) + w (Sum.inr 2) + w (Sum.inr 7) = 1
    linarith [ha_sum]
  -- Edge densities inside Γᵢ
  let e01 : ℝ := ∑ p ∈ P₀, ∑ q ∈ P₁, if adj (Sum.inl p) (Sum.inl q) then w (Sum.inl p) * w (Sum.inl q) else 0
  let e12 : ℝ := ∑ p ∈ P₁, ∑ q ∈ P₂, if adj (Sum.inl p) (Sum.inl q) then w (Sum.inl p) * w (Sum.inl q) else 0
  let e20 : ℝ := ∑ p ∈ P₂, ∑ q ∈ P₀, if adj (Sum.inl q) (Sum.inl p) then w (Sum.inl p) * w (Sum.inl q) else 0
  let d01 : ℝ := e01 / (a₀ * a₁)
  let d12 : ℝ := e12 / (a₁ * a₂)
  let d20 : ℝ := e20 / (a₂ * a₀)
  -- Apply Part 1 (Universal Trybula bound) to (Q₀, Q₁, Q₂)
  have htryb_raw := tripartite_tf_trybula adj hadj_tf Q₀ Q₁ Q₂ w hw0
  have he01_eq : (∑ x ∈ Q₀, ∑ y ∈ Q₁, if adj x y then w x * w y else 0) = e01 := by
    simp only [Q₀, Q₁, e01, Finset.sum_map, Function.Embedding.coeFn_mk]
  have he12_eq : (∑ x ∈ Q₁, ∑ y ∈ Q₂, if adj x y then w x * w y else 0) = e12 := by
    simp only [Q₁, Q₂, e12, Finset.sum_map, Function.Embedding.coeFn_mk]
  have he20_eq : (∑ x ∈ Q₂, ∑ y ∈ Q₀, if adj y x then w x * w y else 0) = e20 := by
    simp only [Q₂, Q₀, e20, Finset.sum_map, Function.Embedding.coeFn_mk]
  dsimp only at htryb_raw
  rw [hQ0_sum, hQ1_sum, hQ2_sum, he01_eq, he12_eq, he20_eq] at htryb_raw
  -- No internal edges inside P₀, P₁, P₂
  have hno_in : ∀ (p q : Fin (3 * i - 1)),
      ((p.val < i ∧ q.val < i) ∨
       (i ≤ p.val ∧ p.val < 2 * i ∧ i ≤ q.val ∧ q.val < 2 * i) ∨
       (2 * i ≤ p.val ∧ 2 * i ≤ q.val)) →
      ¬ adj (Sum.inl p) (Sum.inl q) := by
    intro p q h hxy
    dsimp only [adj] at hxy
    rw [OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.andrasfai_band_iff i (by omega) p q] at hxy
    omega
  -- Helper to extract independent-set weight bounds from hInd_lt
  have hind_union : ∀ (P : Finset (Fin (3 * i - 1))) (T : Finset (Fin 8)),
      (∀ p ∈ P, ∀ q ∈ P, ¬ adj (Sum.inl p) (Sum.inl q)) →
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, ¬ adj (Sum.inr t₁) (Sum.inr t₂)) →
      (∀ p ∈ P, ∀ t ∈ T, ¬ adj (Sum.inl p) (Sum.inr t)) →
      (∑ p ∈ P, w (Sum.inl p)) + (∑ t ∈ T, w (Sum.inr t)) < 2 / 5 := by
    intro P T hPP hTT hPT
    let I : Finset (Fin (3 * i - 1) ⊕ Fin 8) :=
      P.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (P.map ⟨Sum.inl, Sum.inl_injective⟩) (T.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨p, _, rfl⟩; rcases h2 with ⟨t, _, h⟩; cases h
    have hsumI : ∑ z ∈ I, w z = (∑ p ∈ P, w (Sum.inl p)) + (∑ t ∈ T, w (Sum.inr t)) := by
      simp [I, Finset.sum_union hdisj]
    rw [← hsumI]
    apply hInd_lt I
    intro x hx y hy hxy
    simp only [I, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
    rcases hx with ⟨p, hp, rfl⟩ | ⟨t₁, ht₁, rfl⟩ <;> rcases hy with ⟨q, hq, rfl⟩ | ⟨t₂, ht₂, rfl⟩
    · exact hPP p hp q hq hxy
    · exact hPT p hp t₂ ht₂ hxy
    · exact hPT q hq t₁ ht₁ (hadj_symm (Sum.inr t₁) (Sum.inl q) hxy)
    · exact hTT t₁ ht₁ t₂ ht₂ hxy
  have hP0_ind : ∀ p ∈ P₀, ∀ q ∈ P₀, ¬ adj (Sum.inl p) (Sum.inl q) := fun p hp q hq => by
    simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hno_in p q (Or.inl ⟨hp, hq⟩)
  have hP1_ind : ∀ p ∈ P₁, ∀ q ∈ P₁, ¬ adj (Sum.inl p) (Sum.inl q) := fun p hp q hq => by
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hno_in p q (Or.inr (Or.inl ⟨hp.1, hp.2, hq.1, hq.2⟩))
  have hP2_ind : ∀ p ∈ P₂, ∀ q ∈ P₂, ¬ adj (Sum.inl p) (Sum.inl q) := fun p hp q hq => by
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact hno_in p q (Or.inr (Or.inr ⟨hp, hq⟩))
  have hadj_inr : ∀ t₁ t₂ : Fin 8, adj (Sum.inr t₁) (Sum.inr t₂) ↔
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) := fun _ _ => Iff.rfl
  -- Extract all 14 quotient independent-set bounds
  have hI_B1 : w11 3 + w11 4 + w11 5 + w11 6 < 2 / 5 := by
    have h := hind_union ∅ {3, 1, 5, 6} (by simp)
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide) (by simp)
    simp only [Finset.sum_empty, zero_add, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true] at h
    change w (Sum.inr 3) + w (Sum.inr 1) + w (Sum.inr 5) + w (Sum.inr 6) < 2 / 5; linarith
  have hI_B0 : w11 7 + w11 8 + w11 9 + w11 10 < 2 / 5 := by
    have h := hind_union ∅ {0, 4, 2, 7} (by simp)
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide) (by simp)
    simp only [Finset.sum_empty, zero_add, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true] at h
    change w (Sum.inr 0) + w (Sum.inr 4) + w (Sum.inr 2) + w (Sum.inr 7) < 2 / 5; linarith
  have hI_0x : w11 0 + w11 4 + w11 5 + w11 6 < 2 / 5 := by
    have h := hind_union P₀ {1, 5, 6} hP0_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₀ + w (Sum.inr 1) + w (Sum.inr 5) + w (Sum.inr 6) < 2 / 5; linarith
  have hI_1x : w11 1 + w11 3 + w11 5 + w11 6 < 2 / 5 := by
    have h := hind_union P₁ {3, 5, 6} hP1_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₁ + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) < 2 / 5; linarith
  have hI_2x : w11 2 + w11 3 + w11 4 + w11 6 < 2 / 5 := by
    have h := hind_union P₂ {3, 1, 6} hP2_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₂ + w (Sum.inr 3) + w (Sum.inr 1) + w (Sum.inr 6) < 2 / 5; linarith
  have hI_0y : w11 0 + w11 8 + w11 9 + w11 10 < 2 / 5 := by
    have h := hind_union P₀ {4, 2, 7} hP0_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₀ + w (Sum.inr 4) + w (Sum.inr 2) + w (Sum.inr 7) < 2 / 5; linarith
  have hI_1y : w11 1 + w11 7 + w11 9 + w11 10 < 2 / 5 := by
    have h := hind_union P₁ {0, 2, 7} hP1_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₁ + w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 7) < 2 / 5; linarith
  have hI_2y : w11 2 + w11 7 + w11 8 + w11 10 < 2 / 5 := by
    have h := hind_union P₂ {0, 4, 7} hP2_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h
    change a₂ + w (Sum.inr 0) + w (Sum.inr 4) + w (Sum.inr 7) < 2 / 5; linarith
  have hI_10 : w11 1 + w11 3 + w11 7 < 2 / 5 := by
    have h := hind_union P₁ {3, 0} hP1_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₁ + w (Sum.inr 3) + w (Sum.inr 0) < 2 / 5; linarith
  have hI_20 : w11 2 + w11 3 + w11 7 < 2 / 5 := by
    have h := hind_union P₂ {3, 0} hP2_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₂ + w (Sum.inr 3) + w (Sum.inr 0) < 2 / 5; linarith
  have hI_01 : w11 0 + w11 4 + w11 8 < 2 / 5 := by
    have h := hind_union P₀ {1, 4} hP0_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₀ + w (Sum.inr 1) + w (Sum.inr 4) < 2 / 5; linarith
  have hI_21 : w11 2 + w11 4 + w11 8 < 2 / 5 := by
    have h := hind_union P₂ {1, 4} hP2_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₂ + w (Sum.inr 1) + w (Sum.inr 4) < 2 / 5; linarith
  have hI_02 : w11 0 + w11 5 + w11 9 < 2 / 5 := by
    have h := hind_union P₀ {5, 2} hP0_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₀ + w (Sum.inr 5) + w (Sum.inr 2) < 2 / 5; linarith
  have hI_12 : w11 1 + w11 5 + w11 9 < 2 / 5 := by
    have h := hind_union P₁ {5, 2} hP1_ind
      (by intro t₁ h1 t₂ h2; rw [hadj_inr]; revert t₁ h1 t₂ h2; decide)
      (by intro p hp t ht; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> dsimp only [adj] <;> omega)
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, not_false_eq_true] at h
    change a₁ + w (Sum.inr 5) + w (Sum.inr 2) < 2 / 5; linarith
  -- Obtain sparse half on 11-vertex quotient
  obtain ⟨s11, hs11_01, hs11_sum, hs11_q⟩ :=
    quotient_sparse_half_symm h1 h2 w11 d01 d12 d20 hw11_0 hw11_sum
      (by change a₀ + a₁ + a₂ ≤ 1 / 2; linarith [ha_sum])
      (by change w (Sum.inr 0) + w (Sum.inr 4) + w (Sum.inr 2) + w (Sum.inr 7) ≤
                 w (Sum.inr 3) + w (Sum.inr 1) + w (Sum.inr 5) + w (Sum.inr 6); linarith)
      hI_B1 hI_B0 hI_0x hI_1x hI_2x hI_0y hI_1y hI_2y
      hI_10 hI_20 hI_01 hI_21 hI_02 hI_12
      ⟨htryb_raw.1, htryb_raw.2.1⟩ ⟨htryb_raw.2.2.1, htryb_raw.2.2.2.1⟩
      ⟨htryb_raw.2.2.2.2.1, htryb_raw.2.2.2.2.2.1⟩ htryb_raw.2.2.2.2.2.2
  -- Proportional lift s11 → s on Υᵢ⁰⁰
  let c₀ : ℝ := s11 0 / a₀
  let c₁ : ℝ := s11 1 / a₁
  let c₂ : ℝ := s11 2 / a₂
  have hc0 : 0 ≤ c₀ ∧ c₀ ≤ 1 := by
    have ha : 0 ≤ a₀ := hw11_0 0
    have hs : 0 ≤ s11 0 ∧ s11 0 ≤ a₀ := hs11_01 0
    refine ⟨div_nonneg hs.1 ha, ?_⟩
    by_cases h : a₀ = 0
    · simp [c₀, h]
    · exact (div_le_one (lt_of_le_of_ne ha (Ne.symm h))).mpr hs.2
  have hc1 : 0 ≤ c₁ ∧ c₁ ≤ 1 := by
    have ha : 0 ≤ a₁ := hw11_0 1
    have hs : 0 ≤ s11 1 ∧ s11 1 ≤ a₁ := hs11_01 1
    refine ⟨div_nonneg hs.1 ha, ?_⟩
    by_cases h : a₁ = 0
    · simp [c₁, h]
    · exact (div_le_one (lt_of_le_of_ne ha (Ne.symm h))).mpr hs.2
  have hc2 : 0 ≤ c₂ ∧ c₂ ≤ 1 := by
    have ha : 0 ≤ a₂ := hw11_0 2
    have hs : 0 ≤ s11 2 ∧ s11 2 ≤ a₂ := hs11_01 2
    refine ⟨div_nonneg hs.1 ha, ?_⟩
    by_cases h : a₂ = 0
    · simp [c₂, h]
    · exact (div_le_one (lt_of_le_of_ne ha (Ne.symm h))).mpr hs.2
  have hca0 : c₀ * a₀ = s11 0 := by
    by_cases h : a₀ = 0
    · have hs : 0 ≤ s11 0 ∧ s11 0 ≤ a₀ := hs11_01 0; simp [c₀, h]; linarith
    · exact div_mul_cancel₀ _ h
  have hca1 : c₁ * a₁ = s11 1 := by
    by_cases h : a₁ = 0
    · have hs : 0 ≤ s11 1 ∧ s11 1 ≤ a₁ := hs11_01 1; simp [c₁, h]; linarith
    · exact div_mul_cancel₀ _ h
  have hca2 : c₂ * a₂ = s11 2 := by
    by_cases h : a₂ = 0
    · have hs : 0 ≤ s11 2 ∧ s11 2 ≤ a₂ := hs11_01 2; simp [c₂, h]; linarith
    · exact div_mul_cancel₀ _ h
  let s8 : Fin 8 → ℝ := fun t => match t.val with
    | 0 => s11 7 | 1 => s11 4 | 2 => s11 9 | 3 => s11 3
    | 4 => s11 8 | 5 => s11 5 | 6 => s11 6 | _ => s11 10
  let s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ := fun z =>
    match z with
    | Sum.inl p =>
        if p.val < i then c₀ * w (Sum.inl p)
        else if p.val < 2 * i then c₁ * w (Sum.inl p)
        else c₂ * w (Sum.inl p)
    | Sum.inr t => s8 t
  have hs_P0 : ∀ p ∈ P₀, s (Sum.inl p) = c₀ * w (Sum.inl p) := fun p hp => by
    simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [s, hp]
  have hs_P1 : ∀ p ∈ P₁, s (Sum.inl p) = c₁ * w (Sum.inl p) := fun p hp => by
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot : ¬ p.val < i := by omega
    simp [s, hnot, hp.2]
  have hs_P2 : ∀ p ∈ P₂, s (Sum.inl p) = c₂ * w (Sum.inl p) := fun p hp => by
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot1 : ¬ p.val < i := by omega
    have hnot2 : ¬ p.val < 2 * i := by omega
    simp [s, hnot1, hnot2]
  have hsum_P0 : ∑ p ∈ P₀, s (Sum.inl p) = s11 0 := by
    rw [Finset.sum_congr rfl hs_P0, ← Finset.mul_sum]; exact hca0
  have hsum_P1 : ∑ p ∈ P₁, s (Sum.inl p) = s11 1 := by
    rw [Finset.sum_congr rfl hs_P1, ← Finset.mul_sum]; exact hca1
  have hsum_P2 : ∑ p ∈ P₂, s (Sum.inl p) = s11 2 := by
    rw [Finset.sum_congr rfl hs_P2, ← Finset.mul_sum]; exact hca2
  refine ⟨s, ?_, ?_, ?_⟩
  · -- 0 ≤ s z ∧ s z ≤ w z
    intro z
    cases z with
    | inl p =>
      dsimp only [s]
      split_ifs
      · exact ⟨mul_nonneg hc0.1 (hw0 _), by nlinarith only [hc0.2, hw0 (Sum.inl p)]⟩
      · exact ⟨mul_nonneg hc1.1 (hw0 _), by nlinarith only [hc1.2, hw0 (Sum.inl p)]⟩
      · exact ⟨mul_nonneg hc2.1 (hw0 _), by nlinarith only [hc2.2, hw0 (Sum.inl p)]⟩
    | inr t =>
      fin_cases t
      · exact hs11_01 7
      · exact hs11_01 4
      · exact hs11_01 9
      · exact hs11_01 3
      · exact hs11_01 8
      · exact hs11_01 5
      · exact hs11_01 6
      · exact hs11_01 10
  · -- ∑ s = 1/2
    rw [Fintype.sum_sum_type, hP_part, hsum_P0, hsum_P1, hsum_P2, Fin.sum_univ_eight]
    have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [huniv11] at hs11_sum
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs11_sum
    change s11 0 + s11 1 + s11 2 +
        (s11 7 + s11 4 + s11 9 + s11 3 + s11 8 + s11 5 + s11 6 + s11 10) = 1 / 2
    linarith
  · -- Exact quadratic form identity
    have hq_eq : (∑ x, ∑ y, if adj x y then s x * s y else 0) =
        2 * (d01 * s11 0 * s11 1 + d12 * s11 1 * s11 2 + d20 * s11 2 * s11 0 +
          s11 0 * (s11 3 + s11 7) + s11 1 * (s11 4 + s11 8) + s11 2 * (s11 5 + s11 9) +
          (s11 3 + s11 4 + s11 5 + s11 6) * (s11 7 + s11 8 + s11 9 + s11 10) -
          (s11 3 * s11 7 + s11 4 * s11 8 + s11 5 * s11 9)) := by
      -- Split outer and inner sums into Sum.inl + Sum.inr
      have hsplit : (∑ x, ∑ y, if adj x y then s x * s y else 0) =
          (∑ p : Fin (3 * i - 1), ∑ q : Fin (3 * i - 1), if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) +
          (∑ p : Fin (3 * i - 1), ∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) +
          (∑ t : Fin 8, ∑ q : Fin (3 * i - 1), if adj (Sum.inr t) (Sum.inl q) then s (Sum.inr t) * s (Sum.inl q) else 0) +
          (∑ t₁ : Fin 8, ∑ t₂ : Fin 8, if adj (Sum.inr t₁) (Sum.inr t₂) then s (Sum.inr t₁) * s (Sum.inr t₂) else 0) := by
        rw [Fintype.sum_sum_type]
        simp_rw [Fintype.sum_sum_type]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      -- 1) Γ × Γ term = 2 * (d01*s0*s1 + d12*s1*s2 + d20*s2*s0)
      have hc01 : c₀ * c₁ * e01 = d01 * s11 0 * s11 1 := by
        by_cases h0 : a₀ = 0
        · have hs0 : s11 0 = 0 := by have : 0 ≤ s11 0 ∧ s11 0 ≤ a₀ := hs11_01 0; linarith
          simp [c₀, h0, hs0]
        by_cases h1 : a₁ = 0
        · have hs1 : s11 1 = 0 := by have : 0 ≤ s11 1 ∧ s11 1 ≤ a₁ := hs11_01 1; linarith
          simp [c₁, h1, hs1]
        dsimp only [c₀, c₁, d01]; field_simp [h0, h1]
      have hc12 : c₁ * c₂ * e12 = d12 * s11 1 * s11 2 := by
        by_cases h1 : a₁ = 0
        · have hs1 : s11 1 = 0 := by have : 0 ≤ s11 1 ∧ s11 1 ≤ a₁ := hs11_01 1; linarith
          simp [c₁, h1, hs1]
        by_cases h2 : a₂ = 0
        · have hs2 : s11 2 = 0 := by have : 0 ≤ s11 2 ∧ s11 2 ≤ a₂ := hs11_01 2; linarith
          simp [c₂, h2, hs2]
        dsimp only [c₁, c₂, d12]; field_simp [h1, h2]
      have hc20 : c₂ * c₀ * e20 = d20 * s11 2 * s11 0 := by
        by_cases h2 : a₂ = 0
        · have hs2 : s11 2 = 0 := by have : 0 ≤ s11 2 ∧ s11 2 ≤ a₂ := hs11_01 2; linarith
          simp [c₂, h2, hs2]
        by_cases h0 : a₀ = 0
        · have hs0 : s11 0 = 0 := by have : 0 ≤ s11 0 ∧ s11 0 ≤ a₀ := hs11_01 0; linarith
          simp [c₀, h0, hs0]
        dsimp only [c₂, c₀, d20]; field_simp [h2, h0]
      have hGG : (∑ p : Fin (3 * i - 1), ∑ q : Fin (3 * i - 1),
          if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
          2 * (d01 * s11 0 * s11 1 + d12 * s11 1 * s11 2 + d20 * s11 2 * s11 0) := by
        -- Expand both outer and inner sums over P₀, P₁, P₂
        rw [hP_part]
        simp_rw [hP_part]
        simp_rw [Finset.sum_add_distrib]
        -- Diagonal blocks are 0
        have h00 : (∑ p ∈ P₀, ∑ q ∈ P₀, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => if_neg (hP0_ind p hp q hq)
        have h11 : (∑ p ∈ P₁, ∑ q ∈ P₁, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => if_neg (hP1_ind p hp q hq)
        have h22 : (∑ p ∈ P₂, ∑ q ∈ P₂, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => if_neg (hP2_ind p hp q hq)
        -- Off-diagonal blocks
        have h01' : (∑ p ∈ P₀, ∑ q ∈ P₁, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₀ * c₁ * e01 := by
          dsimp only [e01]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [hs_P0 p hp, hs_P1 q hq]; split_ifs <;> ring
        have h10' : (∑ p ∈ P₁, ∑ q ∈ P₀, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₀ * c₁ * e01 := by
          rw [Finset.sum_comm, ← h01']
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hsym : adj (Sum.inl q) (Sum.inl p) ↔ adj (Sum.inl p) (Sum.inl q) :=
            ⟨hadj_symm (Sum.inl q) (Sum.inl p), hadj_symm (Sum.inl p) (Sum.inl q)⟩
          by_cases h : adj (Sum.inl p) (Sum.inl q) <;> simp [hsym, h, mul_comm]
        have h12' : (∑ p ∈ P₁, ∑ q ∈ P₂, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₁ * c₂ * e12 := by
          dsimp only [e12]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [hs_P1 p hp, hs_P2 q hq]; split_ifs <;> ring
        have h21' : (∑ p ∈ P₂, ∑ q ∈ P₁, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₁ * c₂ * e12 := by
          rw [Finset.sum_comm, ← h12']
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hsym : adj (Sum.inl q) (Sum.inl p) ↔ adj (Sum.inl p) (Sum.inl q) :=
            ⟨hadj_symm (Sum.inl q) (Sum.inl p), hadj_symm (Sum.inl p) (Sum.inl q)⟩
          by_cases h : adj (Sum.inl p) (Sum.inl q) <;> simp [hsym, h, mul_comm]
        have h20' : (∑ p ∈ P₂, ∑ q ∈ P₀, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₂ * c₀ * e20 := by
          dsimp only [e20]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hsym : adj (Sum.inl p) (Sum.inl q) ↔ adj (Sum.inl q) (Sum.inl p) :=
            ⟨hadj_symm (Sum.inl p) (Sum.inl q), hadj_symm (Sum.inl q) (Sum.inl p)⟩
          rw [hs_P2 p hp, hs_P0 q hq]
          by_cases h : adj (Sum.inl q) (Sum.inl p) <;> simp [hsym, h] <;> ring
        have h02' : (∑ p ∈ P₀, ∑ q ∈ P₂, if adj (Sum.inl p) (Sum.inl q) then s (Sum.inl p) * s (Sum.inl q) else 0) =
            c₂ * c₀ * e20 := by
          rw [Finset.sum_comm, ← h20']
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hsym : adj (Sum.inl q) (Sum.inl p) ↔ adj (Sum.inl p) (Sum.inl q) :=
            ⟨hadj_symm (Sum.inl q) (Sum.inl p), hadj_symm (Sum.inl p) (Sum.inl q)⟩
          by_cases h : adj (Sum.inl p) (Sum.inl q) <;> simp [hsym, h, mul_comm]
        rw [h00, h11, h22, h01', h10', h12', h21', h20', h02', hc01, hc12, hc20]
        ring
      -- 2) Γ × Fin 8 term = s0*(x0+y0) + s1*(x1+y1) + s2*(x2+y2)
      have hs8_0 : s (Sum.inr 0) = s11 7 := rfl
      have hs8_1 : s (Sum.inr 1) = s11 4 := rfl
      have hs8_2 : s (Sum.inr 2) = s11 9 := rfl
      have hs8_3 : s (Sum.inr 3) = s11 3 := rfl
      have hs8_4 : s (Sum.inr 4) = s11 8 := rfl
      have hs8_5 : s (Sum.inr 5) = s11 5 := rfl
      have hs8_6 : s (Sum.inr 6) = s11 6 := rfl
      have hs8_7 : s (Sum.inr 7) = s11 10 := rfl
      have hGF : (∑ p : Fin (3 * i - 1), ∑ t : Fin 8,
          if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
          s11 0 * (s11 3 + s11 7) + s11 1 * (s11 4 + s11 8) + s11 2 * (s11 5 + s11 9) := by
        rw [hP_part]
        have hF0 : (∑ p ∈ P₀, ∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
            s11 0 * (s11 3 + s11 7) := by
          have : ∀ p ∈ P₀, (∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
              s (Sum.inl p) * (s11 3 + s11 7) := by
            intro p hp; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Fin.sum_univ_eight]
            rw [hs8_0, hs8_1, hs8_2, hs8_3, hs8_4, hs8_5, hs8_6, hs8_7]
            rw [if_pos (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_pos (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega)]
            ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum_P0]
        have hF1 : (∑ p ∈ P₁, ∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
            s11 1 * (s11 4 + s11 8) := by
          have : ∀ p ∈ P₁, (∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
              s (Sum.inl p) * (s11 4 + s11 8) := by
            intro p hp; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Fin.sum_univ_eight]
            rw [hs8_0, hs8_1, hs8_2, hs8_3, hs8_4, hs8_5, hs8_6, hs8_7]
            rw [if_neg (by dsimp only [adj]; omega), if_pos (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_pos (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega)]
            ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum_P1]
        have hF2 : (∑ p ∈ P₂, ∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
            s11 2 * (s11 5 + s11 9) := by
          have : ∀ p ∈ P₂, (∑ t : Fin 8, if adj (Sum.inl p) (Sum.inr t) then s (Sum.inl p) * s (Sum.inr t) else 0) =
              s (Sum.inl p) * (s11 5 + s11 9) := by
            intro p hp; simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Fin.sum_univ_eight]
            rw [hs8_0, hs8_1, hs8_2, hs8_3, hs8_4, hs8_5, hs8_6, hs8_7]
            rw [if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_pos (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_pos (by dsimp only [adj]; omega),
                if_neg (by dsimp only [adj]; omega), if_neg (by dsimp only [adj]; omega)]
            ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum_P2]
        rw [hF0, hF1, hF2]
      have hFG : (∑ t : Fin 8, ∑ q : Fin (3 * i - 1),
          if adj (Sum.inr t) (Sum.inl q) then s (Sum.inr t) * s (Sum.inl q) else 0) =
          s11 0 * (s11 3 + s11 7) + s11 1 * (s11 4 + s11 8) + s11 2 * (s11 5 + s11 9) := by
        rw [Finset.sum_comm, ← hGF]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
        have hsym : adj (Sum.inr t) (Sum.inl p) ↔ adj (Sum.inl p) (Sum.inr t) :=
          ⟨hadj_symm (Sum.inr t) (Sum.inl p), hadj_symm (Sum.inl p) (Sum.inr t)⟩
        by_cases h : adj (Sum.inl p) (Sum.inr t) <;> simp [hsym, h, mul_comm]
      -- 3) Fin 8 × Fin 8 term = 2 * ((x0+x1+x2+x6)*(y0+y1+y2+y7) - (x0*y0 + x1*y1 + x2*y2))
      have hFF : (∑ t₁ : Fin 8, ∑ t₂ : Fin 8,
          if adj (Sum.inr t₁) (Sum.inr t₂) then s (Sum.inr t₁) * s (Sum.inr t₂) else 0) =
          2 * ((s11 3 + s11 4 + s11 5 + s11 6) * (s11 7 + s11 8 + s11 9 + s11 10) -
               (s11 3 * s11 7 + s11 4 * s11 8 + s11 5 * s11 9)) := by
        have hrow : ∀ t₁ : Fin 8, (∑ t₂ : Fin 8,
            if adj (Sum.inr t₁) (Sum.inr t₂) then s (Sum.inr t₁) * s (Sum.inr t₂) else 0) =
            match t₁.val with
            | 0 => s11 7 * (s11 4 + s11 5 + s11 6)
            | 1 => s11 4 * (s11 7 + s11 9 + s11 10)
            | 2 => s11 9 * (s11 4 + s11 3 + s11 6)
            | 3 => s11 3 * (s11 9 + s11 8 + s11 10)
            | 4 => s11 8 * (s11 3 + s11 5 + s11 6)
            | 5 => s11 5 * (s11 8 + s11 7 + s11 10)
            | 6 => s11 6 * (s11 7 + s11 8 + s11 9 + s11 10)
            | _ => s11 10 * (s11 3 + s11 4 + s11 5 + s11 6) := by
          intro t₁
          fin_cases t₁ <;>
          · rw [Fin.sum_univ_eight]
            simp only [hadj_inr]
            dsimp only [s, s8]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 8).val = 3 from rfl,
              show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
              show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
            norm_num; ring
        simp_rw [hrow]
        rw [Fin.sum_univ_eight]
        change s11 7 * (s11 4 + s11 5 + s11 6) + s11 4 * (s11 7 + s11 9 + s11 10) +
            s11 9 * (s11 4 + s11 3 + s11 6) + s11 3 * (s11 9 + s11 8 + s11 10) +
            s11 8 * (s11 3 + s11 5 + s11 6) + s11 5 * (s11 8 + s11 7 + s11 10) +
            s11 6 * (s11 7 + s11 8 + s11 9 + s11 10) + s11 10 * (s11 3 + s11 4 + s11 5 + s11 6) = _
        ring
      rw [hsplit, hGG, hGF, hFG, hFF]
      ring
    rw [hq_eq]
    linarith

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1


