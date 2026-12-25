import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1
import Mathlib

namespace BEC_H2

open Finset SimpleGraph
open scoped Classical

/-! ### Section 1: Fractional triangle factor via Hahn-Banach and 5-case LP dual -/

private lemma dual_triangle_cover_ge {t : ℕ} (ht : 0 < t)
    (R : SimpleGraph (Fin t)) [DecidableRel R.Adj]
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 100)
    (hdeg : ∀ v : Fin t, (2 / 3 - μ) * (t : ℝ) ≤ ((R.neighborFinset v).card : ℝ))
    (hind : ∀ I : Finset (Fin t), (∀ u ∈ I, ∀ v ∈ I, ¬ R.Adj u v) →
      (I.card : ℝ) ≤ (1 / 3 - 10 * μ) * (t : ℝ))
    (y : Fin t → ℝ) (hy0 : ∀ v, 0 ≤ y v)
    (htri : ∀ u v w : Fin t, R.Adj u v → R.Adj u w → R.Adj v w → 1 ≤ y u + y v + y w) :
    (t : ℝ) / 3 ≤ ∑ v : Fin t, y v := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty :=
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  obtain ⟨u₀, -, hu₀_min⟩ := Finset.exists_min_image Finset.univ y huniv_ne
  set a : ℝ := y u₀
  have ha0 : 0 ≤ a := hy0 u₀
  have ha_le : ∀ v : Fin t, a ≤ y v := fun v => hu₀_min v (Finset.mem_univ v)
  by_cases ha3 : (1 / 3 : ℝ) ≤ a
  · calc
      (t : ℝ) / 3 = ∑ _v : Fin t, (1 / 3 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ v : Fin t, y v := Finset.sum_le_sum fun v _ => le_trans ha3 (ha_le v)
  push_neg at ha3
  -- Every vertex has positive degree, so edges exist
  have hNu₀_pos : (0 : ℝ) < ((R.neighborFinset u₀).card : ℝ) := by
    have := hdeg u₀; nlinarith
  have hedges_ne : ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => R.Adj p.1 p.2).Nonempty := by
    have hcard : 0 < (R.neighborFinset u₀).card := by exact_mod_cast hNu₀_pos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    exact ⟨(u₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset R u₀ v).mp hv⟩⟩
  obtain ⟨⟨x₁, x₂⟩, hx_mem, hx_min⟩ :=
    Finset.exists_min_image ((Finset.univ : Finset (Fin t × Fin t)).filter fun p => R.Adj p.1 p.2)
      (fun p => y p.1 + y p.2) hedges_ne
  have hx_adj : R.Adj x₁ x₂ := (Finset.mem_filter.mp hx_mem).2
  set s : ℝ := y x₁ + y x₂
  have hs_min : ∀ u v : Fin t, R.Adj u v → s ≤ y u + y v := fun u v huv =>
    hx_min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have h2a_le_s : 2 * a ≤ s := by
    have h1 := ha_le x₁; have h2 := ha_le x₂; linarith
  have hN_u₀_y : ∀ v ∈ R.neighborFinset u₀, s - a ≤ y v := by
    intro v hv
    have huv : R.Adj u₀ v := (mem_neighborFinset R u₀ v).mp hv
    have h := hs_min u₀ v huv
    linarith
  set N₀ : Finset (Fin t) := R.neighborFinset u₀
  have hN₀_card : (2 / 3 - μ) * (t : ℝ) ≤ (N₀.card : ℝ) := hdeg u₀
  -- Helper: sum of y over a 3-way or 4-way partition via pointwise lower bound
  by_cases hs23 : (2 / 3 : ℝ) ≤ s
  · -- Case A: s >= 2/3
    set S : Finset (Fin t) := Finset.univ.filter fun v => y v < 1 / 3
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, ¬ R.Adj u v := by
      intro u hu v hv huv
      have hu' : y u < 1 / 3 := (Finset.mem_filter.mp hu).2
      have hv' : y v < 1 / 3 := (Finset.mem_filter.mp hv).2
      have := hs_min u v huv
      linarith
    have hS_card : (S.card : ℝ) ≤ (1 / 3 - 10 * μ) * (t : ℝ) := hind S hS_ind
    have hSN₀_disj : Disjoint S N₀ := by
      rw [Finset.disjoint_left]
      intro v hvS hvN
      have h1 : y v < 1 / 3 := (Finset.mem_filter.mp hvS).2
      have h2 : s - a ≤ y v := hN_u₀_y v hvN
      linarith
    let f : Fin t → ℝ := fun v =>
      if v ∈ S then a else if v ∈ N₀ then (2 / 3 - a) else (1 / 3)
    have hf_le : ∀ v : Fin t, f v ≤ y v := by
      intro v
      dsimp only [f]
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]; exact ha_le v
      · simp only [hvS, ↓reduceIte]
        by_cases hvN : v ∈ N₀
        · simp only [hvN, ↓reduceIte]
          have := hN_u₀_y v hvN; linarith
        · simp only [hvN, ↓reduceIte]
          have : ¬ y v < 1 / 3 := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          linarith
    have hsum_f : ∑ v : Fin t, f v =
        (t : ℝ) / 3 + (1 / 3 - a) * ((N₀.card : ℝ) - (S.card : ℝ)) := by
      have hpt : ∀ v : Fin t, f v = (1 / 3 : ℝ) +
          (if v ∈ N₀ then (1 / 3 - a) else 0) - (if v ∈ S then (1 / 3 - a) else 0) := by
        intro v
        dsimp only [f]
        by_cases hvS : v ∈ S
        · have hvN : v ∉ N₀ := Finset.disjoint_left.mp hSN₀_disj hvS
          simp only [hvS, hvN, ↓reduceIte]; ring
        · by_cases hvN : v ∈ N₀
          · simp only [hvS, hvN, ↓reduceIte]; ring
          · simp only [hvS, hvN, ↓reduceIte]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hle : ∑ v : Fin t, f v ≤ ∑ v : Fin t, y v :=
      Finset.sum_le_sum fun v _ => hf_le v
    rw [hsum_f] at hle
    have hdiff_pos : 0 ≤ (N₀.card : ℝ) - (S.card : ℝ) := by nlinarith
    nlinarith
  push_neg at hs23
  -- Case B: s < 2/3
  set S₁ : Finset (Fin t) := Finset.univ.filter fun v => y v < s / 2
  have hS₁_ind : ∀ u ∈ S₁, ∀ v ∈ S₁, ¬ R.Adj u v := by
    intro u hu v hv huv
    have hu' : y u < s / 2 := (Finset.mem_filter.mp hu).2
    have hv' : y v < s / 2 := (Finset.mem_filter.mp hv).2
    have := hs_min u v huv
    linarith
  have hS₁_card : (S₁.card : ℝ) ≤ (1 / 3 - 10 * μ) * (t : ℝ) := hind S₁ hS₁_ind
  have hS₁N₀_disj : Disjoint S₁ N₀ := by
    rw [Finset.disjoint_left]
    intro v hvS hvN
    have h1 : y v < s / 2 := (Finset.mem_filter.mp hvS).2
    have h2 : s - a ≤ y v := hN_u₀_y v hvN
    linarith
  by_cases h2sa : (1 : ℝ) ≤ 2 * s - a
  · -- Subcase B1: 2s - a >= 1
    let f : Fin t → ℝ := fun v =>
      if v ∈ S₁ then a else if v ∈ N₀ then (s - a) else (s / 2)
    have hf_le : ∀ v : Fin t, f v ≤ y v := by
      intro v
      dsimp only [f]
      by_cases hvS : v ∈ S₁
      · simp only [hvS, ↓reduceIte]; exact ha_le v
      · simp only [hvS, ↓reduceIte]
        by_cases hvN : v ∈ N₀
        · simp only [hvN, ↓reduceIte]; exact hN_u₀_y v hvN
        · simp only [hvN, ↓reduceIte]
          have : ¬ y v < s / 2 := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          linarith
    have hsum_f : ∑ v : Fin t, f v =
        (s / 2) * (t : ℝ) + (s / 2 - a) * ((N₀.card : ℝ) - (S₁.card : ℝ)) := by
      have hpt : ∀ v : Fin t, f v = (s / 2) +
          (if v ∈ N₀ then (s / 2 - a) else 0) - (if v ∈ S₁ then (s / 2 - a) else 0) := by
        intro v
        dsimp only [f]
        by_cases hvS : v ∈ S₁
        · have hvN : v ∉ N₀ := Finset.disjoint_left.mp hS₁N₀_disj hvS
          simp only [hvS, hvN, ↓reduceIte]; ring
        · by_cases hvN : v ∈ N₀
          · simp only [hvS, hvN, ↓reduceIte]; ring
          · simp only [hvS, hvN, ↓reduceIte]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hle : ∑ v : Fin t, f v ≤ ∑ v : Fin t, y v :=
      Finset.sum_le_sum fun v _ => hf_le v
    rw [hsum_f] at hle
    have hdiff : (1 / 3 + 9 * μ) * (t : ℝ) ≤ (N₀.card : ℝ) - (S₁.card : ℝ) := by linarith
    have hsa_nn : 0 ≤ s / 2 - a := by linarith
    have h1 : (s / 2) * (t : ℝ) + (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) ≤
        (s / 2) * (t : ℝ) + (s / 2 - a) * ((N₀.card : ℝ) - (S₁.card : ℝ)) := by
      nlinarith only [hdiff, hsa_nn]
    have h2 : (t : ℝ) / 3 ≤ (s / 2) * (t : ℝ) + (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) := by
      have hid : (s / 2) * (t : ℝ) + (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) =
          ((2 * s - a) / 3 + 9 * μ * (s / 2 - a)) * (t : ℝ) := by ring
      rw [hid]
      have h3 : (1 / 3 : ℝ) ≤ (2 * s - a) / 3 + 9 * μ * (s / 2 - a) := by
        nlinarith only [h2sa, hμ0, hsa_nn]
      nlinarith only [h3, ht_pos]
    linarith only [hle, h1, h2]
  push_neg at h2sa
  -- Now 2s - a < 1, so s - a < 1 - s
  set W : Finset (Fin t) := R.neighborFinset x₁ ∩ R.neighborFinset x₂
  have hW_y : ∀ w ∈ W, 1 - s ≤ y w := by
    intro w hw
    have hw1 : R.Adj x₁ w := (mem_neighborFinset R x₁ w).mp (Finset.mem_inter.mp hw).1
    have hw2 : R.Adj x₂ w := (mem_neighborFinset R x₂ w).mp (Finset.mem_inter.mp hw).2
    have := htri x₁ x₂ w hx_adj hw1 hw2
    linarith
  have hW_card : (1 / 3 - 2 * μ) * (t : ℝ) ≤ (W.card : ℝ) := by
    have hunion : (R.neighborFinset x₁ ∪ R.neighborFinset x₂).card ≤ t := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (R.neighborFinset x₁ ∪ R.neighborFinset x₂)
    have hinc := Finset.card_union_add_card_inter (R.neighborFinset x₁) (R.neighborFinset x₂)
    have hincR : ((R.neighborFinset x₁ ∪ R.neighborFinset x₂).card : ℝ) + (W.card : ℝ) =
        ((R.neighborFinset x₁).card : ℝ) + ((R.neighborFinset x₂).card : ℝ) := by
      exact_mod_cast hinc
    have hunionR : ((R.neighborFinset x₁ ∪ R.neighborFinset x₂).card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast hunion
    have hd1 := hdeg x₁; have hd2 := hdeg x₂
    linarith
  have hS₁W_disj : Disjoint S₁ W := by
    rw [Finset.disjoint_left]
    intro v hvS hvW
    have h1 : y v < s / 2 := (Finset.mem_filter.mp hvS).2
    have h2 : 1 - s ≤ y v := hW_y v hvW
    linarith
  by_cases hsa3 : (1 / 3 : ℝ) ≤ s - a
  · -- Subcase B2: s - a >= 1/3 and 2s - a < 1
    set Kset : Finset (Fin t) := N₀ ∪ W
    have hK_card : (2 / 3 - μ) * (t : ℝ) ≤ (Kset.card : ℝ) := by
      have : (N₀.card : ℝ) ≤ (Kset.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.subset_union_left
      linarith
    have hS₁K_disj : Disjoint S₁ Kset := Finset.disjoint_union_right.mpr ⟨hS₁N₀_disj, hS₁W_disj⟩
    let f : Fin t → ℝ := fun v =>
      if v ∈ W then (1 - s)
      else if v ∈ Kset then (s - a)
      else if v ∈ S₁ then a
      else (s / 2)
    have hf_le : ∀ v : Fin t, f v ≤ y v := by
      intro v
      dsimp only [f]
      by_cases hvW : v ∈ W
      · simp only [hvW, ↓reduceIte]; exact hW_y v hvW
      · simp only [hvW, ↓reduceIte]
        by_cases hvK : v ∈ Kset
        · simp only [hvK, ↓reduceIte]
          have hvN : v ∈ N₀ := (Finset.mem_union.mp hvK).resolve_right hvW
          exact hN_u₀_y v hvN
        · simp only [hvK, ↓reduceIte]
          by_cases hvS : v ∈ S₁
          · simp only [hvS, ↓reduceIte]; exact ha_le v
          · simp only [hvS, ↓reduceIte]
            have : ¬ y v < s / 2 := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            linarith
    have hsum_f : ∑ v : Fin t, f v =
        (s / 2) * (t : ℝ) + (1 - 2 * s + a) * (W.card : ℝ) +
          (s / 2 - a) * ((Kset.card : ℝ) - (S₁.card : ℝ)) := by
      have hpt : ∀ v : Fin t, f v = (s / 2) +
          (if v ∈ W then (1 - 2 * s + a) else 0) +
          (if v ∈ Kset then (s / 2 - a) else 0) -
          (if v ∈ S₁ then (s / 2 - a) else 0) := by
        intro v
        dsimp only [f]
        by_cases hvW : v ∈ W
        · have hvK : v ∈ Kset := Finset.mem_union_right _ hvW
          have hvS : v ∉ S₁ := Finset.disjoint_left.mp hS₁W_disj.symm hvW
          simp only [hvW, hvK, hvS, ↓reduceIte]; ring
        · by_cases hvK : v ∈ Kset
          · have hvS : v ∉ S₁ := Finset.disjoint_left.mp hS₁K_disj.symm hvK
            simp only [hvW, hvK, hvS, ↓reduceIte]; ring
          · by_cases hvS : v ∈ S₁
            · simp only [hvW, hvK, hvS, ↓reduceIte]; ring
            · simp only [hvW, hvK, hvS, ↓reduceIte]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hle : ∑ v : Fin t, f v ≤ ∑ v : Fin t, y v :=
      Finset.sum_le_sum fun v _ => hf_le v
    rw [hsum_f] at hle
    have hdiff : (1 / 3 + 9 * μ) * (t : ℝ) ≤ (Kset.card : ℝ) - (S₁.card : ℝ) := by linarith
    have hc1 : 0 < 1 - 2 * s + a := by linarith
    have hc2 : 0 ≤ s / 2 - a := by linarith
    have h1 : (s / 2) * (t : ℝ) + (1 - 2 * s + a) * ((1 / 3 - 2 * μ) * (t : ℝ)) +
        (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) ≤
        (s / 2) * (t : ℝ) + (1 - 2 * s + a) * (W.card : ℝ) +
          (s / 2 - a) * ((Kset.card : ℝ) - (S₁.card : ℝ)) := by
      nlinarith only [hW_card, hdiff, hc1, hc2]
    have hmu_pos : 0 < -2 + (17 / 2 : ℝ) * s - 11 * a := by linarith only [hsa3, hs23]
    have h2 : (t : ℝ) / 3 ≤
        (s / 2) * (t : ℝ) + (1 - 2 * s + a) * ((1 / 3 - 2 * μ) * (t : ℝ)) +
          (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) := by
      have hid : (s / 2) * (t : ℝ) + (1 - 2 * s + a) * ((1 / 3 - 2 * μ) * (t : ℝ)) +
          (s / 2 - a) * ((1 / 3 + 9 * μ) * (t : ℝ)) =
          (t : ℝ) / 3 + μ * (-2 + (17 / 2 : ℝ) * s - 11 * a) * (t : ℝ) := by ring
      rw [hid]
      have hpos : 0 ≤ μ * (-2 + (17 / 2 : ℝ) * s - 11 * a) * (t : ℝ) := by positivity
      linarith only [hpos]
    linarith only [hle, h1, h2]
  push_neg at hsa3
  -- Subcase B3: s - a < 1/3 (hence y x₁ < 1/3 and y x₂ < 1/3, so x₁, x₂ ∈ Z)
  set Z : Finset (Fin t) := Finset.univ.filter fun v => y v < 1 / 3
  set VZ : Finset (Fin t) := Zᶜ
  have hZ_tf : ∀ u ∈ Z, ∀ v ∈ Z, ∀ w ∈ Z, ¬ (R.Adj u v ∧ R.Adj u w ∧ R.Adj v w) := by
    intro u hu v hv w hw ⟨h1, h2, h3⟩
    have hu' : y u < 1 / 3 := (Finset.mem_filter.mp hu).2
    have hv' : y v < 1 / 3 := (Finset.mem_filter.mp hv).2
    have hw' : y w < 1 / 3 := (Finset.mem_filter.mp hw).2
    have := htri u v w h1 h2 h3
    linarith
  have hx₁_Z : x₁ ∈ Z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := ha_le x₂; linarith
  have hx₂_Z : x₂ ∈ Z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := ha_le x₁; linarith
  have hNx_VZ : ∀ x ∈ Z, (1 / 3 + 9 * μ) * (t : ℝ) ≤ ((R.neighborFinset x ∩ VZ).card : ℝ) := by
    intro x hx
    have hind_x : ∀ u ∈ R.neighborFinset x ∩ Z, ∀ v ∈ R.neighborFinset x ∩ Z, ¬ R.Adj u v := by
      intro u hu v hv huv
      exact hZ_tf x hx u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
        ⟨(mem_neighborFinset R x u).mp (Finset.mem_inter.mp hu).1,
         (mem_neighborFinset R x v).mp (Finset.mem_inter.mp hv).1, huv⟩
    have hcard_Z : ((R.neighborFinset x ∩ Z).card : ℝ) ≤ (1 / 3 - 10 * μ) * (t : ℝ) :=
      hind _ hind_x
    have hsplit : (R.neighborFinset x ∩ Z).card + (R.neighborFinset x ∩ VZ).card =
        (R.neighborFinset x).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; by_cases hv : v ∈ Z <;> simp [VZ, hv]
      · rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hsplitR : ((R.neighborFinset x ∩ Z).card : ℝ) + ((R.neighborFinset x ∩ VZ).card : ℝ) =
        ((R.neighborFinset x).card : ℝ) := by exact_mod_cast hsplit
    have hd := hdeg x
    linarith
  have hW_sub_VZ : W ⊆ VZ := by
    intro w hw
    rw [Finset.mem_compl, Finset.mem_filter]
    intro ⟨_, hlt⟩
    have := hW_y w hw
    linarith
  have hVZ_card : (1 / 3 + 9 * μ) * (t : ℝ) ≤ (VZ.card : ℝ) := by
    have h1 := hNx_VZ x₁ hx₁_Z
    have h2 : ((R.neighborFinset x₁ ∩ VZ).card : ℝ) ≤ (VZ.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    linarith
  have hW_card2 : 2 * (1 / 3 + 9 * μ) * (t : ℝ) - (VZ.card : ℝ) ≤ (W.card : ℝ) := by
    have h1 := hNx_VZ x₁ hx₁_Z
    have h2 := hNx_VZ x₂ hx₂_Z
    have hunion_sub : (R.neighborFinset x₁ ∩ VZ) ∪ (R.neighborFinset x₂ ∩ VZ) ⊆ VZ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hinter_sub : (R.neighborFinset x₁ ∩ VZ) ∩ (R.neighborFinset x₂ ∩ VZ) ⊆ W := by
      intro w hw
      rw [Finset.mem_inter] at hw ⊢
      exact ⟨(Finset.mem_inter.mp hw.1).1, (Finset.mem_inter.mp hw.2).1⟩
    have hinc := Finset.card_union_add_card_inter (R.neighborFinset x₁ ∩ VZ) (R.neighborFinset x₂ ∩ VZ)
    have hincR : (((R.neighborFinset x₁ ∩ VZ) ∪ (R.neighborFinset x₂ ∩ VZ)).card : ℝ) +
        (((R.neighborFinset x₁ ∩ VZ) ∩ (R.neighborFinset x₂ ∩ VZ)).card : ℝ) =
        ((R.neighborFinset x₁ ∩ VZ).card : ℝ) + ((R.neighborFinset x₂ ∩ VZ).card : ℝ) := by
      exact_mod_cast hinc
    have huR : (((R.neighborFinset x₁ ∩ VZ) ∪ (R.neighborFinset x₂ ∩ VZ)).card : ℝ) ≤ (VZ.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hunion_sub
    have hiR : (((R.neighborFinset x₁ ∩ VZ) ∩ (R.neighborFinset x₂ ∩ VZ)).card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hinter_sub
    linarith
  have hS₁_sub_Z : S₁ ⊆ Z := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := (Finset.mem_filter.mp hv).2; linarith
  set ZN₀ : Finset (Fin t) := Z ∩ N₀
  have hZN₀_card : (N₀.card : ℝ) - (VZ.card : ℝ) ≤ (ZN₀.card : ℝ) := by
    have hsplit : (Z ∩ N₀).card + (VZ ∩ N₀).card = N₀.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; by_cases hv : v ∈ Z <;> simp [VZ, hv]
      · rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
    have hsplitR : (ZN₀.card : ℝ) + ((VZ ∩ N₀).card : ℝ) = (N₀.card : ℝ) := by exact_mod_cast hsplit
    have hle : ((VZ ∩ N₀).card : ℝ) ≤ (VZ.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith
  have hS₁ZN₀_disj : Disjoint S₁ ZN₀ :=
    Finset.disjoint_of_subset_right Finset.inter_subset_right hS₁N₀_disj
  let f : Fin t → ℝ := fun v =>
    if v ∈ W then (1 - s)
    else if v ∈ VZ then (1 / 3)
    else if v ∈ ZN₀ then (s - a)
    else if v ∈ S₁ then a
    else (s / 2)
  have hf_le : ∀ v : Fin t, f v ≤ y v := by
    intro v
    dsimp only [f]
    by_cases hvW : v ∈ W
    · simp only [hvW, ↓reduceIte]; exact hW_y v hvW
    · simp only [hvW, ↓reduceIte]
      by_cases hvVZ : v ∈ VZ
      · simp only [hvVZ, ↓reduceIte]
        have : ¬ y v < 1 / 3 := fun h =>
          (Finset.mem_compl.mp hvVZ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      · simp only [hvVZ, ↓reduceIte]
        by_cases hvZN : v ∈ ZN₀
        · simp only [hvZN, ↓reduceIte]; exact hN_u₀_y v (Finset.mem_inter.mp hvZN).2
        · simp only [hvZN, ↓reduceIte]
          by_cases hvS : v ∈ S₁
          · simp only [hvS, ↓reduceIte]; exact ha_le v
          · simp only [hvS, ↓reduceIte]
            have : ¬ y v < s / 2 := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            linarith
  have hsum_f : ∑ v : Fin t, f v =
      (s / 2) * (t : ℝ) + (1 / 3 - s / 2) * (VZ.card : ℝ) + (2 / 3 - s) * (W.card : ℝ) +
        (s / 2 - a) * ((ZN₀.card : ℝ) - (S₁.card : ℝ)) := by
    have hpt : ∀ v : Fin t, f v = (s / 2) +
        (if v ∈ VZ then (1 / 3 - s / 2) else 0) +
        (if v ∈ W then (2 / 3 - s) else 0) +
        (if v ∈ ZN₀ then (s / 2 - a) else 0) -
        (if v ∈ S₁ then (s / 2 - a) else 0) := by
      intro v
      dsimp only [f]
      by_cases hvW : v ∈ W
      · have hvVZ : v ∈ VZ := hW_sub_VZ hvW
        have hvZ : v ∉ Z := Finset.mem_compl.mp hvVZ
        have hvZN : v ∉ ZN₀ := fun h => hvZ (Finset.mem_inter.mp h).1
        have hvS : v ∉ S₁ := fun h => hvZ (hS₁_sub_Z h)
        simp only [hvW, hvVZ, hvZN, hvS, ↓reduceIte]; ring
      · by_cases hvVZ : v ∈ VZ
        · have hvZ : v ∉ Z := Finset.mem_compl.mp hvVZ
          have hvZN : v ∉ ZN₀ := fun h => hvZ (Finset.mem_inter.mp h).1
          have hvS : v ∉ S₁ := fun h => hvZ (hS₁_sub_Z h)
          simp only [hvW, hvVZ, hvZN, hvS, ↓reduceIte]; ring
        · by_cases hvZN : v ∈ ZN₀
          · have hvS : v ∉ S₁ := Finset.disjoint_left.mp hS₁ZN₀_disj.symm hvZN
            simp only [hvW, hvVZ, hvZN, hvS, ↓reduceIte]; ring
          · by_cases hvS : v ∈ S₁
            · simp only [hvW, hvVZ, hvZN, hvS, ↓reduceIte]; ring
            · simp only [hvW, hvVZ, hvZN, hvS, ↓reduceIte]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∑ v : Fin t, f v ≤ ∑ v : Fin t, y v :=
    Finset.sum_le_sum fun v _ => hf_le v
  rw [hsum_f] at hle
  -- Now prove (t/3) <= (s/2)t + (1/3 - s/2)|VZ| + (2/3 - s)|W| + (s/2 - a)(|ZN₀| - |S₁|)
  set Δ : ℝ := s / 2 - a with hΔ_def
  have hΔ_nn : 0 ≤ Δ := by linarith only [h2a_le_s, hΔ_def]
  have hΔ_le : Δ ≤ 1 / 3 - s / 2 := by linarith only [hsa3, hΔ_def]
  have hcoeff : 0 < 1 / 3 - s / 2 := by linarith only [hs23]
  have hBase_ge : (t : ℝ) / 3 + (1 / 3 - s / 2) * (5 * μ * (t : ℝ)) ≤
      (s / 2) * (t : ℝ) + (1 / 3 - s / 2) * (VZ.card : ℝ) + (2 / 3 - s) * (W.card : ℝ) := by
    have hp2w : (1 + 5 * μ) * (t : ℝ) ≤ (VZ.card : ℝ) + 2 * (W.card : ℝ) := by
      have hμt : 0 < μ * (t : ℝ) := mul_pos hμ0 ht_pos
      by_cases hp : (VZ.card : ℝ) ≤ (1 / 3 + 20 * μ) * (t : ℝ)
      · linarith only [hW_card2, hp, hμt]
      · linarith only [hW_card, hp, hμt]
    have hmul : (1 / 3 - s / 2) * ((1 + 5 * μ) * (t : ℝ)) ≤
        (1 / 3 - s / 2) * ((VZ.card : ℝ) + 2 * (W.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hp2w hcoeff.le
    linarith only [hmul]
  by_cases hcase : (S₁.card : ℝ) ≤ (ZN₀.card : ℝ)
  · have hterm1 : 0 ≤ (1 / 3 - s / 2) * (5 * μ * (t : ℝ)) := by positivity
    have hterm2 : 0 ≤ Δ * ((ZN₀.card : ℝ) - (S₁.card : ℝ)) :=
      mul_nonneg hΔ_nn (by linarith only [hcase])
    linarith only [hle, hBase_ge, hterm1, hterm2]
  · push_neg at hcase
    set δ : ℝ := (VZ.card : ℝ) - ((N₀.card : ℝ) - (S₁.card : ℝ)) with hδ_def
    have hδ_pos : 0 < δ := by linarith only [hZN₀_card, hcase, hδ_def]
    have hZN_S₁ : -δ ≤ (ZN₀.card : ℝ) - (S₁.card : ℝ) := by linarith only [hZN₀_card, hδ_def]
    have hp2w_δ : (1 + 5 * μ) * (t : ℝ) + δ ≤ (VZ.card : ℝ) + 2 * (W.card : ℝ) := by
      have hN_S₁ : (1 / 3 + 9 * μ) * (t : ℝ) ≤ (N₀.card : ℝ) - (S₁.card : ℝ) := by
        linarith only [hN₀_card, hS₁_card]
      linarith only [hW_card, hN_S₁, hδ_def]
    have hBase_δ : (t : ℝ) / 3 + (1 / 3 - s / 2) * (5 * μ * (t : ℝ) + δ) ≤
        (s / 2) * (t : ℝ) + (1 / 3 - s / 2) * (VZ.card : ℝ) + (2 / 3 - s) * (W.card : ℝ) := by
      have hmul : (1 / 3 - s / 2) * ((1 + 5 * μ) * (t : ℝ) + δ) ≤
          (1 / 3 - s / 2) * ((VZ.card : ℝ) + 2 * (W.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hp2w_δ hcoeff.le
      linarith only [hmul]
    have hΔ_term : -(Δ * δ) ≤ Δ * ((ZN₀.card : ℝ) - (S₁.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hZN_S₁ hΔ_nn
      linarith only [this]
    have hΔ_dom : Δ * δ ≤ (1 / 3 - s / 2) * δ := mul_le_mul_of_nonneg_right hΔ_le hδ_pos.le
    have hterm1 : 0 ≤ (1 / 3 - s / 2) * (5 * μ * (t : ℝ)) := by positivity
    linarith only [hle, hBase_δ, hΔ_term, hΔ_dom, hterm1]

private def triFinset {t : ℕ} (R : SimpleGraph (Fin t)) [DecidableRel R.Adj] :
    Finset (Finset (Fin t)) :=
  Finset.univ.filter fun T => T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → R.Adj u v

private lemma exists_fractional_triangle_factor {t : ℕ} (ht : 0 < t)
    (R : SimpleGraph (Fin t)) [DecidableRel R.Adj]
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 100)
    (hdeg : ∀ v : Fin t, (2 / 3 - μ) * (t : ℝ) ≤ ((R.neighborFinset v).card : ℝ))
    (hind : ∀ I : Finset (Fin t), (∀ u ∈ I, ∀ v ∈ I, ¬ R.Adj u v) →
      (I.card : ℝ) ≤ (1 / 3 - 10 * μ) * (t : ℝ)) :
    ∃ w : Finset (Fin t) → ℝ,
      (∀ T, 0 ≤ w T) ∧
      (∀ T, w T ≠ 0 → T ∈ triFinset R) ∧
      (∀ i : Fin t, ∑ T ∈ triFinset R, (if i ∈ T then w T else 0) = 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  -- First show triFinset R is nonempty
  have hT_ne : (triFinset R).Nonempty := by
    let u₀ : Fin t := ⟨0, ht⟩
    have hd0 : (0 : ℝ) < ((R.neighborFinset u₀).card : ℝ) := by
      have := hdeg u₀; nlinarith
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by exact_mod_cast hd0 : 0 < (R.neighborFinset u₀).card)
    have h01 : R.Adj u₀ u₁ := (mem_neighborFinset R u₀ u₁).mp hu₁
    have hinter : (1 / 3 - 2 * μ) * (t : ℝ) ≤
        ((R.neighborFinset u₀ ∩ R.neighborFinset u₁).card : ℝ) := by
      have hunion_nat : (R.neighborFinset u₀ ∪ R.neighborFinset u₁).card ≤ t := by
        simpa [Fintype.card_fin] using Finset.card_le_univ
          (R.neighborFinset u₀ ∪ R.neighborFinset u₁)
      have hunion : ((R.neighborFinset u₀ ∪ R.neighborFinset u₁).card : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hunion_nat
      have hinc : ((R.neighborFinset u₀ ∪ R.neighborFinset u₁).card : ℝ) +
          ((R.neighborFinset u₀ ∩ R.neighborFinset u₁).card : ℝ) =
          ((R.neighborFinset u₀).card : ℝ) + ((R.neighborFinset u₁).card : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter (R.neighborFinset u₀) (R.neighborFinset u₁)
      have h1 := hdeg u₀; have h2 := hdeg u₁; linarith
    have hinter_pos : 0 < (R.neighborFinset u₀ ∩ R.neighborFinset u₁).card := by
      have : (0 : ℝ) < ((R.neighborFinset u₀ ∩ R.neighborFinset u₁).card : ℝ) := by nlinarith
      exact_mod_cast this
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hinter_pos
    have h02 : R.Adj u₀ u₂ := (mem_neighborFinset R u₀ u₂).mp (Finset.mem_inter.mp hu₂).1
    have h12 : R.Adj u₁ u₂ := (mem_neighborFinset R u₁ u₂).mp (Finset.mem_inter.mp hu₂).2
    refine ⟨{u₀, u₁, u₂}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12.ne]
      · simp [h01.ne, h02.ne]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hab rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hab rfl).elim
  let vec : Finset (Fin t) → (Fin t → ℝ) := fun T i => if i ∈ T then 1 else 0
  let S_gen : Set (Fin t → ℝ) := vec '' ((triFinset R : Finset (Finset (Fin t))) : Set (Finset (Fin t)))
  let K : Set (Fin t → ℝ) := convexHull ℝ S_gen
  let p₀ : Fin t → ℝ := fun _ => (3 : ℝ) / (t : ℝ)
  have hp₀_mem : p₀ ∈ K := by
    by_contra hp₀_not
    have hK_conv : Convex ℝ K := convex_convexHull ℝ S_gen
    have hK_closed : IsClosed K :=
      (Set.Finite.isCompact_convexHull ℝ ((Finset.finite_toSet (triFinset R)).image vec)).isClosed
    obtain ⟨L, c, hLp₀, hLK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hp₀_not
    let y₀ : Fin t → ℝ := fun i => L (Pi.single i (1 : ℝ))
    have hL_eq : ∀ x : Fin t → ℝ, L x = ∑ i : Fin t, x i * y₀ i := by
      intro x
      have hx : x = ∑ i : Fin t, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    have hLp₀_val : L p₀ = (3 / (t : ℝ)) * ∑ i : Fin t, y₀ i := by
      rw [hL_eq p₀, ← Finset.mul_sum]
    have hLT_gt : ∀ T ∈ triFinset R, (3 / (t : ℝ)) * ∑ i : Fin t, y₀ i < ∑ i ∈ T, y₀ i := by
      intro T hT
      have hmem : vec T ∈ K := subset_convexHull ℝ S_gen ⟨T, hT, rfl⟩
      have hlt : L p₀ < L (vec T) := lt_trans hLp₀ (hLK (vec T) hmem)
      rw [hLp₀_val, hL_eq (vec T)] at hlt
      have hsum : ∑ i : Fin t, vec T i * y₀ i = ∑ i ∈ T, y₀ i := by
        simp [vec, Finset.sum_ite_mem]
      rwa [hsum] at hlt
    have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    obtain ⟨i_min, -, hi_min⟩ := Finset.exists_min_image Finset.univ y₀ huniv_ne
    let m₀ : ℝ := y₀ i_min
    let y₁ : Fin t → ℝ := fun i => y₀ i - m₀
    have hy₁_nn : ∀ i, 0 ≤ y₁ i := fun i => sub_nonneg.mpr (hi_min i (Finset.mem_univ i))
    have hsum_y₁ : (3 / (t : ℝ)) * ∑ i : Fin t, y₁ i = (3 / (t : ℝ)) * ∑ i : Fin t, y₀ i - 3 * m₀ := by
      have : ∑ i : Fin t, y₁ i = (∑ i : Fin t, y₀ i) - (t : ℝ) * m₀ := by
        simp [y₁, Finset.sum_sub_distrib]
      rw [this]
      field_simp
    have hLT₁_gt : ∀ T ∈ triFinset R, (3 / (t : ℝ)) * ∑ i : Fin t, y₁ i < ∑ i ∈ T, y₁ i := by
      intro T hT
      have hcard : T.card = 3 := (Finset.mem_filter.mp hT).2.1
      have hT_sub : ∑ i ∈ T, y₁ i = (∑ i ∈ T, y₀ i) - 3 * m₀ := by
        simp [y₁, Finset.sum_sub_distrib, hcard]
      rw [hsum_y₁, hT_sub]
      linarith [hLT_gt T hT]
    obtain ⟨T_min, hT_min_mem, hT_min⟩ :=
      Finset.exists_min_image (triFinset R) (fun T => ∑ i ∈ T, y₁ i) hT_ne
    let M : ℝ := ∑ i ∈ T_min, y₁ i
    have hsum_y₁_nn : 0 ≤ ∑ i : Fin t, y₁ i := Finset.sum_nonneg fun i _ => hy₁_nn i
    have hM_gt : (3 / (t : ℝ)) * ∑ i : Fin t, y₁ i < M := hLT₁_gt T_min hT_min_mem
    have hM_pos : 0 < M := lt_of_le_of_lt (by positivity) hM_gt
    let y : Fin t → ℝ := fun i => y₁ i / M
    have hy_nn : ∀ i, 0 ≤ y i := fun i => div_nonneg (hy₁_nn i) hM_pos.le
    have hy_tri : ∀ u v w : Fin t, R.Adj u v → R.Adj u w → R.Adj v w → 1 ≤ y u + y v + y w := by
      intro u v w huv huw hvw
      have hT : ({u, v, w} : Finset (Fin t)) ∈ triFinset R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hvw.ne]
          · simp [huv.ne, huw.ne]
        · intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact huv
          · exact huw
          · exact huv.symm
          · exact (hab rfl).elim
          · exact hvw
          · exact huw.symm
          · exact hvw.symm
          · exact (hab rfl).elim
      have hgeM : M ≤ ∑ i ∈ ({u, v, w} : Finset (Fin t)), y₁ i := hT_min _ hT
      have hsum_eq : ∑ i ∈ ({u, v, w} : Finset (Fin t)), y₁ i = y₁ u + y₁ v + y₁ w := by
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · ring
        · simp [hvw.ne]
        · simp [huv.ne, huw.ne]
      rw [hsum_eq] at hgeM
      have hdiv : (1 : ℝ) ≤ (y₁ u + y₁ v + y₁ w) / M := (one_le_div hM_pos).mpr hgeM
      simpa [y, add_div] using hdiv
    have hdual := dual_triangle_cover_ge ht R hμ0 hμ1 hdeg hind y hy_nn hy_tri
    have hsum_y_lt : ∑ i : Fin t, y i < (t : ℝ) / 3 := by
      have hrew : ∑ i : Fin t, y i = (∑ i : Fin t, y₁ i) / M := by
        simp [y, Finset.sum_div]
      rw [hrew, div_lt_iff₀ hM_pos]
      have h1 : (t : ℝ) / 3 * ((3 / (t : ℝ)) * ∑ i : Fin t, y₁ i) < (t : ℝ) / 3 * M :=
        mul_lt_mul_of_pos_left hM_gt (by positivity)
      have h2 : (t : ℝ) / 3 * ((3 / (t : ℝ)) * ∑ i : Fin t, y₁ i) = ∑ i : Fin t, y₁ i := by
        field_simp
      linarith
    linarith
  -- Extract convex combination weights from p₀ ∈ convexHull ℝ S_gen
  rw [show K = convexHull ℝ (vec '' ((triFinset R : Finset (Finset (Fin t))) : Set (Finset (Fin t)))) from rfl] at hp₀_mem
  rw [← Finset.coe_image, Finset.convexHull_eq] at hp₀_mem
  rcases hp₀_mem with ⟨lam, hlam_nn, hlam_sum, hlam_comb⟩
  -- Pull back weights from (triFinset R).image vec to triFinset R (vec is injective!)
  have hvec_inj : Function.Injective vec := by
    intro T₁ T₂ heq
    ext i
    have hi := congrFun heq i
    dsimp only [vec] at hi
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2] at hi ⊢
  let w : Finset (Fin t) → ℝ := fun T =>
    if T ∈ triFinset R then ((t : ℝ) / 3) * lam (vec T) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro T
    dsimp only [w]
    split_ifs with hT
    · exact mul_nonneg (by positivity) (hlam_nn (vec T) (Finset.mem_image_of_mem vec hT))
    · exact le_rfl
  · intro T hne
    dsimp only [w] at hne
    by_contra hnot
    simp [hnot] at hne
  · intro i
    have hcomb := hlam_comb
    rw [Finset.centerMass_eq_of_sum_1 _ id hlam_sum] at hcomb
    have hi := congrFun hcomb i
    simp only [Finset.sum_apply, Pi.smul_apply, id_eq, smul_eq_mul] at hi
    rw [Finset.sum_image (fun a _ b _ h => hvec_inj h)] at hi
    have hsum_w : ∑ T ∈ triFinset R, (if i ∈ T then w T else 0) =
        ((t : ℝ) / 3) * ∑ T ∈ triFinset R, lam (vec T) * vec T i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only [w, vec]
      simp only [hT, ↓reduceIte]
      split_ifs <;> ring
    rw [hsum_w, hi]
    dsimp only [p₀]
    field_simp

/-! ### Section 2: Almost-triangle-tiling via Szemerédi regularity -/

private lemma card_interedges_eq_sum_filter {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (A B : Finset (Fin N)) :
    (G.interedges A B).card = ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
  have h1 : (G.interedges A B).card = ∑ a ∈ A, (B.filter (G.Adj a)).card :=
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1.card_interedges_eq_sum G.Adj A B
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ext b
  simp [SimpleGraph.mem_neighborFinset, and_comm]

private lemma exists_triangle_in_uniform_triple {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {η d θ : ℝ} (hη0 : 0 < η) (hd0 : 0 < d) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hd1 : d ≤ 1) (hη_le : η ≤ θ * d / 4)
    {A B C A' B' C' : Finset (Fin N)}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hC_ne : C.Nonempty)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hC' : C' ⊆ C)
    (hA'_card : θ * (A.card : ℝ) ≤ (A'.card : ℝ))
    (hB'_card : θ * (B.card : ℝ) ≤ (B'.card : ℝ))
    (hC'_card : θ * (C.card : ℝ) ≤ (C'.card : ℝ))
    (hAB_u : G.IsUniform η A B) (hAC_u : G.IsUniform η A C) (hBC_u : G.IsUniform η B C)
    (hAB_d : d ≤ (G.edgeDensity A B : ℝ))
    (hAC_d : d ≤ (G.edgeDensity A C : ℝ))
    (hBC_d : d ≤ (G.edgeDensity B C : ℝ)) :
    ∃ a ∈ A', ∃ b ∈ B', ∃ c ∈ C', G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC_ne.card_pos
  have hη_lt_d : η < d / 2 := by nlinarith
  have hd_η_pos : 0 < d - η := by linarith
  have hη_le_θ : η ≤ θ / 4 := by nlinarith
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (mul_pos hθ0 hB_pos) hB'_card
  have hC'_pos : (0 : ℝ) < (C'.card : ℝ) := lt_of_lt_of_le (mul_pos hθ0 hC_pos) hC'_card
  have hηB : (B.card : ℝ) * η ≤ (B'.card : ℝ) := by nlinarith
  have hηC : (C.card : ℝ) * η ≤ (C'.card : ℝ) := by nlinarith
  have hbad_bound : ∀ {X X' : Finset (Fin N)}, X.Nonempty → X' ⊆ X →
      (X.card : ℝ) * η ≤ (X'.card : ℝ) → (0 : ℝ) < (X'.card : ℝ) →
      G.IsUniform η A X → d ≤ (G.edgeDensity A X : ℝ) →
      ((A'.filter fun a => ((G.neighborFinset a ∩ X').card : ℝ) < (d - η) * (X'.card : ℝ)).card : ℝ)
        < (A.card : ℝ) * η := by
    intro X X' hX_ne hX' hηX hX'_pos hAX_u hAX_d
    set Bad := A'.filter fun a => ((G.neighborFinset a ∩ X').card : ℝ) < (d - η) * (X'.card : ℝ)
    by_contra hge
    push Not at hge
    have hBad_pos : (0 : ℝ) < (Bad.card : ℝ) := lt_of_lt_of_le (mul_pos hA_pos hη0) hge
    have hBad_ne : Bad.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBad_pos)
    have hBad_sub : Bad ⊆ A := (Finset.filter_subset _ _).trans hA'
    have huni := hAX_u hBad_sub hX' hge hηX
    have hdens_gt : d - η < (G.edgeDensity Bad X' : ℝ) := by
      have habs := abs_lt.mp huni
      linarith
    have hed_eq : (G.edgeDensity Bad X' : ℝ) =
        ((G.interedges Bad X').card : ℝ) / ((Bad.card : ℝ) * (X'.card : ℝ)) := by
      simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
      push_cast; rfl
    rw [hed_eq, lt_div_iff₀ (mul_pos hBad_pos hX'_pos)] at hdens_gt
    have hsum_lt : ((G.interedges Bad X').card : ℝ) < (d - η) * ((Bad.card : ℝ) * (X'.card : ℝ)) := by
      rw [card_interedges_eq_sum_filter, Nat.cast_sum]
      calc ∑ a ∈ Bad, ((G.neighborFinset a ∩ X').card : ℝ)
          < ∑ _a ∈ Bad, (d - η) * (X'.card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hBad_ne fun a ha => (Finset.mem_filter.mp ha).2
        _ = (Bad.card : ℝ) * ((d - η) * (X'.card : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (d - η) * ((Bad.card : ℝ) * (X'.card : ℝ)) := by ring
    linarith
  let BadB := A'.filter fun a => ((G.neighborFinset a ∩ B').card : ℝ) < (d - η) * (B'.card : ℝ)
  let BadC := A'.filter fun a => ((G.neighborFinset a ∩ C').card : ℝ) < (d - η) * (C'.card : ℝ)
  have hBadB : (BadB.card : ℝ) < (A.card : ℝ) * η :=
    hbad_bound hB_ne hB' hηB hB'_pos hAB_u hAB_d
  have hBadC : (BadC.card : ℝ) < (A.card : ℝ) * η :=
    hbad_bound hC_ne hC' hηC hC'_pos hAC_u hAC_d
  have hgood_ne : (A' \ (BadB ∪ BadC)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : A' ⊆ BadB ∪ BadC := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (A'.card : ℝ) ≤ (BadB.card : ℝ) + (BadC.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le BadB BadC)
    nlinarith
  obtain ⟨a, ha⟩ := hgood_ne
  rw [Finset.mem_sdiff, Finset.mem_union] at ha
  obtain ⟨haA', ha_not⟩ := ha
  push Not at ha_not
  obtain ⟨ha_notB, ha_notC⟩ := ha_not
  have hNaB : (d - η) * (B'.card : ℝ) ≤ ((G.neighborFinset a ∩ B').card : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact ha_notB (Finset.mem_filter.mpr ⟨haA', hlt⟩)
  have hNaC : (d - η) * (C'.card : ℝ) ≤ ((G.neighborFinset a ∩ C').card : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact ha_notC (Finset.mem_filter.mpr ⟨haA', hlt⟩)
  set B'' := G.neighborFinset a ∩ B'
  set C'' := G.neighborFinset a ∩ C'
  have hB''_sub : B'' ⊆ B := Finset.inter_subset_right.trans hB'
  have hC''_sub : C'' ⊆ C := Finset.inter_subset_right.trans hC'
  have hB''_card : (B.card : ℝ) * η ≤ (B''.card : ℝ) := by
    have h1 : (d - η) * (θ * (B.card : ℝ)) ≤ (d - η) * (B'.card : ℝ) :=
      mul_le_mul_of_nonneg_left hB'_card hd_η_pos.le
    have h2 : η ≤ (d - η) * θ := by nlinarith
    have h3 : (B.card : ℝ) * η ≤ (B.card : ℝ) * ((d - η) * θ) :=
      mul_le_mul_of_nonneg_left h2 hB_pos.le
    linarith
  have hC''_card : (C.card : ℝ) * η ≤ (C''.card : ℝ) := by
    have h1 : (d - η) * (θ * (C.card : ℝ)) ≤ (d - η) * (C'.card : ℝ) :=
      mul_le_mul_of_nonneg_left hC'_card hd_η_pos.le
    have h2 : η ≤ (d - η) * θ := by nlinarith
    have h3 : (C.card : ℝ) * η ≤ (C.card : ℝ) * ((d - η) * θ) :=
      mul_le_mul_of_nonneg_left h2 hC_pos.le
    linarith
  have hBC_u' := hBC_u hB''_sub hC''_sub hB''_card hC''_card
  have hdens_pos : (0 : ℝ) < (G.edgeDensity B'' C'' : ℝ) := by
    have habs := abs_lt.mp hBC_u'
    linarith
  have hB''_pos : (0 : ℝ) < (B''.card : ℝ) := lt_of_lt_of_le (mul_pos hB_pos hη0) hB''_card
  have hC''_pos : (0 : ℝ) < (C''.card : ℝ) := lt_of_lt_of_le (mul_pos hC_pos hη0) hC''_card
  have hed_eq : (G.edgeDensity B'' C'' : ℝ) =
      ((G.interedges B'' C'').card : ℝ) / ((B''.card : ℝ) * (C''.card : ℝ)) := by
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
    push_cast; rfl
  rw [hed_eq, div_pos_iff_of_pos_right (mul_pos hB''_pos hC''_pos)] at hdens_pos
  have hinter_ne : (G.interedges B'' C'').Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hdens_pos)
  obtain ⟨⟨b, c⟩, hbc⟩ := hinter_ne
  rw [SimpleGraph.mk_mem_interedges_iff] at hbc
  obtain ⟨hb, hc, hbc_adj⟩ := hbc
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb hc
  exact ⟨a, haA', b, hb.2, c, hc.2, hb.1, hc.1, hbc_adj⟩

private lemma extract_triangles_from_list {N t₀ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (R₀ : SimpleGraph (Fin t₀))
    (parts₀ : Fin t₀ → Finset (Fin N))
    (hdisj : Pairwise fun i j => Disjoint (parts₀ i) (parts₀ j))
    (hne : ∀ i : Fin t₀, (parts₀ i).Nonempty)
    {η d θ : ℝ} (hη0 : 0 < η) (hd0 : 0 < d) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hd1 : d ≤ 1) (hη_le : η ≤ θ * d / 4)
    (hR₀_u : ∀ i j : Fin t₀, R₀.Adj i j →
      G.IsUniform η (parts₀ i) (parts₀ j) ∧ d ≤ (G.edgeDensity (parts₀ i) (parts₀ j) : ℝ))
    (L : List (Fin t₀ × Fin t₀ × Fin t₀))
    (hL_tri : ∀ tr ∈ L, tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 ∧
      R₀.Adj tr.1 tr.2.1 ∧ R₀.Adj tr.1 tr.2.2 ∧ R₀.Adj tr.2.1 tr.2.2)
    (hL_cap : ∀ v : Fin t₀,
      ((L.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) : ℕ) : ℝ) ≤
        (1 - θ) * ((parts₀ v).card : ℝ)) :
    ∃ f : Fin L.length × Fin 3 ↪ Fin N,
      (∀ idx a b, a ≠ b → G.Adj (f (idx, a)) (f (idx, b))) ∧
      (∀ v : Fin t₀,
        ((Finset.univ.image f) ∩ parts₀ v).card ≤
          L.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v))) := by
  classical
  induction L with
  | nil =>
    refine ⟨⟨fun p => Fin.elim0 p.1, fun p => Fin.elim0 p.1⟩, fun idx => Fin.elim0 idx, ?_⟩
    intro v
    simp
  | cons hd tl ih =>
    rcases hd with ⟨i, j, k⟩
    have hhd := hL_tri (i, j, k) List.mem_cons_self
    obtain ⟨hij, hik, hjk, hRij, hRik, hRjk⟩ := hhd
    have htl_tri : ∀ tr ∈ tl, tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 ∧
        R₀.Adj tr.1 tr.2.1 ∧ R₀.Adj tr.1 tr.2.2 ∧ R₀.Adj tr.2.1 tr.2.2 :=
      fun tr htr => hL_tri tr (List.mem_cons_of_mem _ htr)
    have hcount_cons : ∀ v : Fin t₀,
        ((i, j, k) :: tl).countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) =
          (if i = v ∨ j = v ∨ k = v then 1 else 0) +
            tl.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) := by
      intro v
      rw [List.countP_cons]
      by_cases h : i = v ∨ j = v ∨ k = v <;> simp [h, add_comm]
    have htl_cap : ∀ v : Fin t₀,
        ((tl.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) : ℕ) : ℝ) ≤
          (1 - θ) * ((parts₀ v).card : ℝ) := by
      intro v
      have hle : tl.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) ≤
          ((i, j, k) :: tl).countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) := by
        rw [hcount_cons]; omega
      exact (Nat.cast_le.mpr hle).trans (hL_cap v)
    obtain ⟨f', hf'_adj, hf'_cap⟩ := ih htl_tri htl_cap
    set S' : Finset (Fin N) := Finset.univ.image f'
    have hrem_card : ∀ v : Fin t₀, θ * ((parts₀ v).card : ℝ) ≤ ((parts₀ v \ S').card : ℝ) := by
      intro v
      have hsc : (parts₀ v \ S').card + (S' ∩ parts₀ v).card = (parts₀ v).card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter (parts₀ v) S'
      have hle1 : ((S' ∩ parts₀ v).card : ℝ) ≤ (1 - θ) * ((parts₀ v).card : ℝ) :=
        (Nat.cast_le.mpr (hf'_cap v)).trans (htl_cap v)
      have hscR : ((parts₀ v \ S').card : ℝ) + ((S' ∩ parts₀ v).card : ℝ) = ((parts₀ v).card : ℝ) := by
        exact_mod_cast hsc
      linarith
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      exists_triangle_in_uniform_triple G hη0 hd0 hθ0 hθ1 hd1 hη_le
        (hne i) (hne j) (hne k)
        Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
        (hrem_card i) (hrem_card j) (hrem_card k)
        (hR₀_u i j hRij).1 (hR₀_u i k hRik).1 (hR₀_u j k hRjk).1
        (hR₀_u i j hRij).2 (hR₀_u i k hRik).2 (hR₀_u j k hRjk).2
    rw [Finset.mem_sdiff] at ha hb hc
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp (hdisj hij) ha.1 (h ▸ hb.1)
    have hac_ne : a ≠ c := fun h => Finset.disjoint_left.mp (hdisj hik) ha.1 (h ▸ hc.1)
    have hbc_ne : b ≠ c := fun h => Finset.disjoint_left.mp (hdisj hjk) hb.1 (h ▸ hc.1)
    let pick3 : Fin 3 → Fin N := ![a, b, c]
    have hpick3_inj : Function.Injective pick3 := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [pick3] at hxy ⊢
      · exact (hab_ne hxy).elim
      · exact (hac_ne hxy).elim
      · exact (hab_ne hxy.symm).elim
      · exact (hbc_ne hxy).elim
      · exact (hac_ne hxy.symm).elim
      · exact (hbc_ne hxy.symm).elim
    have hpick3_notS : ∀ r : Fin 3, pick3 r ∉ S' := by
      intro r
      fin_cases r
      · exact ha.2
      · exact hb.2
      · exact hc.2
    let gFun : Fin ((i, j, k) :: tl).length × Fin 3 → Fin N := fun p =>
      Fin.cases (motive := fun _ => Fin N) (pick3 p.2) (fun idx' => f' (idx', p.2)) p.1
    have hg_inj : Function.Injective gFun := by
      intro p₁ p₂ hp
      rcases p₁ with ⟨idx₁, r₁⟩
      rcases p₂ with ⟨idx₂, r₂⟩
      rcases Fin.eq_zero_or_eq_succ idx₁ with rfl | ⟨idx₁', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ idx₂ with rfl | ⟨idx₂', rfl⟩
        · simp only [gFun, Fin.cases_zero] at hp
          exact Prod.ext rfl (hpick3_inj hp)
        · simp only [gFun, Fin.cases_zero, Fin.cases_succ] at hp
          exact (hpick3_notS r₁ (hp ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (idx₂', r₂)))).elim
      · rcases Fin.eq_zero_or_eq_succ idx₂ with rfl | ⟨idx₂', rfl⟩
        · simp only [gFun, Fin.cases_zero, Fin.cases_succ] at hp
          exact (hpick3_notS r₂ (hp.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (idx₁', r₁)))).elim
        · simp only [gFun, Fin.cases_succ] at hp
          have heq := f'.injective hp
          cases heq
          rfl
    let f : Fin ((i, j, k) :: tl).length × Fin 3 ↪ Fin N := ⟨gFun, hg_inj⟩
    refine ⟨f, ?_, ?_⟩
    · intro idx r₁ r₂ hr
      refine Fin.cases ?_ ?_ idx
      · simp only [f, Function.Embedding.coeFn_mk, gFun, Fin.cases_zero]
        fin_cases r₁ <;> fin_cases r₂ <;> simp [pick3] at hr ⊢
        · exact hab
        · exact hac
        · exact hab.symm
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
      · intro idx'
        simp only [f, Function.Embedding.coeFn_mk, gFun, Fin.cases_succ]
        exact hf'_adj idx' r₁ r₂ hr
    · intro v
      rw [hcount_cons]
      have himg : Finset.univ.image f ⊆ insert a (insert b (insert c S')) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨idx, r⟩, _, rfl⟩
        refine Fin.cases ?_ ?_ idx
        · simp only [f, Function.Embedding.coeFn_mk, gFun, Fin.cases_zero]
          fin_cases r <;> simp [pick3]
        · intro idx'
          simp only [f, Function.Embedding.coeFn_mk, gFun, Fin.cases_succ]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f' (Finset.mem_univ (idx', r)))))
      have hinter_sub : (Finset.univ.image f) ∩ parts₀ v ⊆
          ({a, b, c} ∩ parts₀ v) ∪ (S' ∩ parts₀ v) := by
        intro x hx
        rw [Finset.mem_inter] at hx
        have hx' := himg hx.1
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl | hxS
        · exact Or.inl ⟨Or.inl rfl, hx.2⟩
        · exact Or.inl ⟨Or.inr (Or.inl rfl), hx.2⟩
        · exact Or.inl ⟨Or.inr (Or.inr rfl), hx.2⟩
        · exact Or.inr ⟨hxS, hx.2⟩
      have hcard_abc : (({a, b, c} : Finset (Fin N)) ∩ parts₀ v).card ≤
          if i = v ∨ j = v ∨ k = v then 1 else 0 := by
        by_cases hvi : i = v
        · subst hvi
          have hb_not : b ∉ parts₀ i := fun h => Finset.disjoint_left.mp (hdisj hij) h hb.1
          have hc_not : c ∉ parts₀ i := fun h => Finset.disjoint_left.mp (hdisj hik) h hc.1
          have heq : ({a, b, c} : Finset (Fin N)) ∩ parts₀ i = {a} := by
            ext x; simp [ha.1, hb_not, hc_not]
          rw [heq]; simp
        · by_cases hvj : j = v
          · subst hvj
            have ha_not : a ∉ parts₀ j := fun h => Finset.disjoint_left.mp (hdisj hij) ha.1 h
            have hc_not : c ∉ parts₀ j := fun h => Finset.disjoint_left.mp (hdisj hjk) h hc.1
            have heq : ({a, b, c} : Finset (Fin N)) ∩ parts₀ j = {b} := by
              ext x; simp [hb.1, ha_not, hc_not]
            rw [heq]; simp
          · by_cases hvk : k = v
            · subst hvk
              have ha_not : a ∉ parts₀ k := fun h => Finset.disjoint_left.mp (hdisj hik) ha.1 h
              have hb_not : b ∉ parts₀ k := fun h => Finset.disjoint_left.mp (hdisj hjk) hb.1 h
              have heq : ({a, b, c} : Finset (Fin N)) ∩ parts₀ k = {c} := by
                ext x; simp [hc.1, ha_not, hb_not]
              rw [heq]; simp
            · have ha_not : a ∉ parts₀ v := fun h => Finset.disjoint_left.mp (hdisj hvi) ha.1 h
              have hb_not : b ∉ parts₀ v := fun h => Finset.disjoint_left.mp (hdisj hvj) hb.1 h
              have hc_not : c ∉ parts₀ v := fun h => Finset.disjoint_left.mp (hdisj hvk) hc.1 h
              have heq : ({a, b, c} : Finset (Fin N)) ∩ parts₀ v = ∅ := by
                ext x; simp [ha_not, hb_not, hc_not]
              rw [heq]; simp [hvi, hvj, hvk]
      calc ((Finset.univ.image f) ∩ parts₀ v).card
          ≤ (({a, b, c} ∩ parts₀ v) ∪ (S' ∩ parts₀ v)).card := Finset.card_le_card hinter_sub
        _ ≤ ({a, b, c} ∩ parts₀ v).card + (S' ∩ parts₀ v).card := Finset.card_union_le _ _
        _ ≤ (if i = v ∨ j = v ∨ k = v then 1 else 0) +
              tl.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) :=
            Nat.add_le_add hcard_abc (hf'_cap v)

private lemma regularity_bad_cluster_lb {N t : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset (Fin N))) (e : Fin t ≃ P.parts)
    (ht_pos : 0 < t) {ε d δ η' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hd0 : 0 < d) (hd_le : d ≤ 1 / 3) (hδ0 : 0 < δ) (hδ_ε : δ ≤ ε / 200) (hδ_1 : δ ≤ 1)
    (hN_real_pos : (0 : ℝ) < (N : ℝ)) (h_t_δ : 8 * ((t : ℝ) + 1) ≤ δ * (N : ℝ))
    (hdeg : ∀ v : Fin N, (2 / 3 - ε / 100) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ))
    (hdisj : Pairwise fun i j => Disjoint (e i).1 (e j).1)
    (hcov : ∀ x : Fin N, ∃ i : Fin t, x ∈ (e i).1)
    (hcard_parts : ∀ i : Fin t, N / t ≤ (e i).1.card ∧ (e i).1.card ≤ N / t + 1)
    (i : Fin t)
    (hdegR_lt : (((Finset.univ.filter fun j : Fin t =>
        i ≠ j ∧ G.IsUniform η' (e i).1 (e j).1 ∧ d ≤ (G.edgeDensity (e i).1 (e j).1 : ℝ)).card) : ℝ) <
      (2 / 3 - ε / 100 - d - δ) * (t : ℝ)) :
    (1 / 2) * δ * (N : ℝ) ^ 2 ≤ (t : ℝ) *
      ((((e i).1 ×ˢ (Finset.univ : Finset (Fin N))) ∩
        (((P.nonUniforms G η').biUnion fun uv => uv.1 ×ˢ uv.2) ∪
          P.parts.biUnion Finset.offDiag)).card : ℝ) := by
  classical
  let parts : Fin t → Finset (Fin N) := fun k => (e k).1
  have hparts_mem : ∀ k : Fin t, parts k ∈ P.parts := fun k => (e k).2
  have hparts_ne : ∀ k : Fin t, (parts k).Nonempty := fun k => P.nonempty_of_mem_parts (hparts_mem k)
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  let BadNonUni : Finset (Fin N × Fin N) := (P.nonUniforms G η').biUnion fun uv => uv.1 ×ˢ uv.2
  let BadDiag : Finset (Fin N × Fin N) := P.parts.biUnion Finset.offDiag
  let Bi : Finset (Fin N × Fin N) := (parts i ×ˢ Finset.univ) ∩ (BadNonUni ∪ BadDiag)
  let Ei : Finset (Fin N × Fin N) := (parts i ×ˢ Finset.univ).filter fun p => G.Adj p.1 p.2
  have hEi_eq : Ei.card = ∑ x ∈ parts i, (G.neighborFinset x).card := by
    have : Ei = G.interedges (parts i) Finset.univ := by
      ext ⟨x, y⟩; simp [Ei, SimpleGraph.mk_mem_interedges_iff]
    rw [this, card_interedges_eq_sum_filter]
    refine Finset.sum_congr rfl fun x _ => by simp
  have hEi_lo : ((parts i).card : ℝ) * ((2 / 3 - ε / 100) * (N : ℝ)) ≤ (Ei.card : ℝ) := by
    rw [hEi_eq, Nat.cast_sum]
    calc ((parts i).card : ℝ) * ((2 / 3 - ε / 100) * (N : ℝ))
        = ∑ _x ∈ parts i, (2 / 3 - ε / 100) * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ parts i, ((G.neighborFinset x).card : ℝ) := Finset.sum_le_sum fun x _ => hdeg x
  let GoodJ : Finset (Fin t) :=
    Finset.univ.filter fun j : Fin t =>
      i ≠ j ∧ G.IsUniform η' (parts i) (parts j) ∧ d ≤ (G.edgeDensity (parts i) (parts j) : ℝ)
  let SparseJ : Finset (Fin t) :=
    Finset.univ.filter fun j : Fin t =>
      j ≠ i ∧ (G.edgeDensity (parts i) (parts j) : ℝ) < d
  have hEi_sub : Ei ⊆
      (GoodJ.biUnion fun j => parts i ×ˢ parts j) ∪
      (SparseJ.biUnion fun j => G.interedges (parts i) (parts j)) ∪ Bi := by
    intro ⟨x, y⟩ hxy
    simp only [Ei, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hxy
    obtain ⟨hxi, hadj⟩ := hxy
    obtain ⟨j, hyj⟩ := hcov y
    by_cases hGij : i ≠ j ∧ G.IsUniform η' (parts i) (parts j) ∧
        d ≤ (G.edgeDensity (parts i) (parts j) : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGij⟩,
          Finset.mem_product.mpr ⟨hxi, hyj⟩⟩))
    · by_cases hij : i = j
      · subst hij
        refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxi, Finset.mem_univ _⟩,
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨parts i, hparts_mem i,
            Finset.mem_offDiag.mpr ⟨hxi, hyj, G.ne_of_adj hadj⟩⟩)⟩)
      · by_cases huni : G.IsUniform η' (parts i) (parts j)
        · have hd_lt : (G.edgeDensity (parts i) (parts j) : ℝ) < d := by
            by_contra hge; exact hGij ⟨hij, huni, le_of_not_gt hge⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hij, hd_lt⟩,
              G.mk_mem_interedges_iff.mpr ⟨hxi, hyj, hadj⟩⟩))
        · have hp_ne : parts i ≠ parts j := fun h => hij (e.injective (Subtype.ext h))
          refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxi, Finset.mem_univ _⟩,
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(parts i, parts j),
              (P.mk_mem_nonUniforms G).mpr ⟨hparts_mem i, hparts_mem j, hp_ne, huni⟩,
              Finset.mem_product.mpr ⟨hxi, hyj⟩⟩)⟩)
  have hcard_Good : ((GoodJ.biUnion fun j => parts i ×ˢ parts j).card : ℝ) ≤
      (GoodJ.card : ℝ) * (((parts i).card : ℝ) * ((N / t + 1 : ℕ) : ℝ)) := by
    have h1 := Finset.card_biUnion_le (s := GoodJ) (t := fun j => parts i ×ˢ parts j)
    have h2 : ∑ j ∈ GoodJ, (parts i ×ˢ parts j).card ≤
        ∑ _j ∈ GoodJ, (parts i).card * (N / t + 1) :=
      Finset.sum_le_sum fun j _ => by
        rw [Finset.card_product]; exact Nat.mul_le_mul_left _ (hcard_parts j).2
    have h3 := h1.trans h2
    rw [Finset.sum_const, smul_eq_mul] at h3
    exact_mod_cast h3
  have hcard_Sparse : ((SparseJ.biUnion fun j => G.interedges (parts i) (parts j)).card : ℝ) ≤
      d * ((parts i).card : ℝ) * (N : ℝ) := by
    have h1R : ((SparseJ.biUnion fun j => G.interedges (parts i) (parts j)).card : ℝ) ≤
        ∑ j ∈ SparseJ, ((G.interedges (parts i) (parts j)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := SparseJ) (t := fun j => G.interedges (parts i) (parts j))
    have h2 : ∑ j ∈ SparseJ, ((G.interedges (parts i) (parts j)).card : ℝ) ≤
        ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hd_lt : (G.edgeDensity (parts i) (parts j) : ℝ) < d := (Finset.mem_filter.mp hj).2.2
      have hed : (G.edgeDensity (parts i) (parts j) : ℝ) =
          ((G.interedges (parts i) (parts j)).card : ℝ) /
            (((parts i).card : ℝ) * ((parts j).card : ℝ)) := by
        simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]; push_cast; rfl
      have hpos : (0 : ℝ) < ((parts i).card : ℝ) * ((parts j).card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (hparts_ne i).card_pos) (Nat.cast_pos.mpr (hparts_ne j).card_pos)
      rw [hed, div_lt_iff₀ hpos] at hd_lt
      linarith only [hd_lt]
    have h3 : ∑ j ∈ SparseJ, ((parts j).card : ℝ) ≤ (N : ℝ) := by
      have hdisjS : (SparseJ : Set (Fin t)).PairwiseDisjoint parts := fun a _ b _ hab => hdisj hab
      have hsum_nat : ∑ j ∈ SparseJ, (parts j).card ≤ N := by
        rw [← Finset.card_biUnion hdisjS]
        exact (Finset.card_le_univ _).trans (by simp)
      exact_mod_cast hsum_nat
    calc ((SparseJ.biUnion fun j => G.interedges (parts i) (parts j)).card : ℝ)
        ≤ ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) := h1R.trans h2
      _ = d * ((parts i).card : ℝ) * ∑ j ∈ SparseJ, ((parts j).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ d * ((parts i).card : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hEi_hi : (Ei.card : ℝ) ≤
      (GoodJ.card : ℝ) * (((parts i).card : ℝ) * ((N / t + 1 : ℕ) : ℝ)) +
      d * ((parts i).card : ℝ) * (N : ℝ) + (Bi.card : ℝ) := by
    have h3 := (Finset.card_le_card hEi_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h3R : (Ei.card : ℝ) ≤
        ((GoodJ.biUnion fun j => parts i ×ˢ parts j).card : ℝ) +
        ((SparseJ.biUnion fun j => G.interedges (parts i) (parts j)).card : ℝ) +
        (Bi.card : ℝ) := by exact_mod_cast h3
    linarith only [h3R, hcard_Good, hcard_Sparse]
  have hpi_lo : (N : ℝ) - (t : ℝ) ≤ (t : ℝ) * ((parts i).card : ℝ) := by
    have hdiv : N - t ≤ t * (N / t) := by
      have := Nat.div_add_mod N t; have := Nat.mod_lt N ht_pos; omega
    have hmul : t * (N / t) ≤ t * (parts i).card := Nat.mul_le_mul_left t (hcard_parts i).1
    have hle : N ≤ t * (parts i).card + t := by omega
    have hleR : (N : ℝ) ≤ (t : ℝ) * ((parts i).card : ℝ) + (t : ℝ) := by exact_mod_cast hle
    linarith only [hleR]
  have hpi_hi : (t : ℝ) * ((parts i).card : ℝ) ≤ (N : ℝ) + (t : ℝ) := by
    have hdiv : t * (N / t) ≤ N := Nat.mul_div_le N t
    have hmul : t * (parts i).card ≤ t * (N / t + 1) := Nat.mul_le_mul_left t (hcard_parts i).2
    have hle : t * (parts i).card ≤ N + t := by linarith
    exact_mod_cast hle
  have hdiv_hi : (t : ℝ) * ((N / t + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (t : ℝ) := by
    have hdiv : t * (N / t) ≤ N := Nat.mul_div_le N t
    have hle : t * (N / t + 1) ≤ N + t := by linarith
    exact_mod_cast hle
  have hEi_chain : ((parts i).card : ℝ) * ((2 / 3 - ε / 100) * (N : ℝ)) * (t : ℝ) ≤
      (t : ℝ) * ((GoodJ.card : ℝ) * (((parts i).card : ℝ) * ((N / t + 1 : ℕ) : ℝ))) +
      d * ((t : ℝ) * ((parts i).card : ℝ)) * (N : ℝ) + (t : ℝ) * (Bi.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hEi_lo.trans hEi_hi) ht_real_pos.le
    linarith only [h1]
  have hcoef_nn : 0 ≤ 2 / 3 - ε / 100 - d - δ := by
    have h0 : (0 : ℝ) ≤ (GoodJ.card : ℝ) := Nat.cast_nonneg _
    have hlt : 0 < (2 / 3 - ε / 100 - d - δ) * (t : ℝ) := lt_of_le_of_lt h0 hdegR_lt
    exact le_of_lt (pos_of_mul_pos_left hlt ht_real_pos.le)
  have hGood_clean : (t : ℝ) * ((GoodJ.card : ℝ) * (((parts i).card : ℝ) * ((N / t + 1 : ℕ) : ℝ))) ≤
      (2 / 3 - ε / 100 - d - δ) * ((N : ℝ) + (t : ℝ)) ^ 2 := by
    have ha : (GoodJ.card : ℝ) * ((t : ℝ) * ((parts i).card : ℝ)) ≤
        ((2 / 3 - ε / 100 - d - δ) * (t : ℝ)) * ((N : ℝ) + (t : ℝ)) :=
      mul_le_mul hdegR_lt.le hpi_hi (by positivity) (mul_nonneg hcoef_nn ht_real_pos.le)
    have h1 : (GoodJ.card : ℝ) * ((t : ℝ) * ((parts i).card : ℝ)) * ((t : ℝ) * ((N / t + 1 : ℕ) : ℝ)) ≤
        ((2 / 3 - ε / 100 - d - δ) * (t : ℝ)) * ((N : ℝ) + (t : ℝ)) * ((N : ℝ) + (t : ℝ)) :=
      mul_le_mul ha hdiv_hi (by positivity) (by positivity)
    have h2 : (t : ℝ) * ((GoodJ.card : ℝ) * (((parts i).card : ℝ) * ((N / t + 1 : ℕ) : ℝ))) * (t : ℝ) ≤
        (2 / 3 - ε / 100 - d - δ) * ((N : ℝ) + (t : ℝ)) ^ 2 * (t : ℝ) := by linarith only [h1]
    exact le_of_mul_le_mul_right h2 ht_real_pos
  have hSparse_clean : d * ((t : ℝ) * ((parts i).card : ℝ)) * (N : ℝ) ≤
      d * ((N : ℝ) + (t : ℝ)) * (N : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_hi hd0.le) hN_real_pos.le
    linarith only [h2]
  have hLo_clean : ((N : ℝ) - (t : ℝ)) * ((2 / 3 - ε / 100) * (N : ℝ)) ≤
      ((parts i).card : ℝ) * ((2 / 3 - ε / 100) * (N : ℝ)) * (t : ℝ) := by
    have hc : 0 ≤ (2 / 3 - ε / 100) * (N : ℝ) := mul_nonneg (by linarith only [hε1]) hN_real_pos.le
    linarith only [mul_le_mul_of_nonneg_right hpi_lo hc]
  have ht_le_N : (t : ℝ) ≤ (N : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right hδ_1 hN_real_pos.le
    linarith only [h_t_δ, h2]
  have h4tN : 4 * (t : ℝ) * (N : ℝ) ≤ (1 / 2) * δ * (N : ℝ) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [h_t_δ] : 4 * (t : ℝ) ≤ (1 / 2) * δ * (N : ℝ)) hN_real_pos.le
    linarith only [h2]
  have ht2 : (t : ℝ) ^ 2 ≤ (t : ℝ) * (N : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left ht_le_N ht_real_pos.le]
  have hrem : (2 / 3 - ε / 100 - d - δ) * (2 * (t : ℝ) * (N : ℝ) + (t : ℝ) ^ 2) ≤
      3 * (t : ℝ) * (N : ℝ) := by
    have h1 : 2 * (t : ℝ) * (N : ℝ) + (t : ℝ) ^ 2 ≤ 3 * (t : ℝ) * (N : ℝ) := by linarith only [ht2]
    have h2 : 2 / 3 - ε / 100 - d - δ ≤ 1 := by linarith only [hε0, hd0, hδ0]
    have h3 := mul_le_mul h2 h1 (by positivity) zero_le_one
    linarith only [h3]
  have hrem2 : (2 / 3 - ε / 100 + d) * ((t : ℝ) * (N : ℝ)) ≤ (t : ℝ) * (N : ℝ) := by
    have h1 : 2 / 3 - ε / 100 + d ≤ 1 := by linarith only [hε0, hd_le]
    have h2 : 0 ≤ (t : ℝ) * (N : ℝ) := mul_nonneg ht_real_pos.le hN_real_pos.le
    linarith only [mul_le_mul_of_nonneg_right h1 h2]
  have hexp : ((N : ℝ) + (t : ℝ)) ^ 2 = (N : ℝ) ^ 2 + (2 * (t : ℝ) * (N : ℝ) + (t : ℝ) ^ 2) := by ring
  rw [hexp] at hGood_clean
  linarith only [hEi_chain, hGood_clean, hSparse_clean, hLo_clean, h4tN, hrem, hrem2]

private lemma regularity_reduced_graph (ε κ : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) :
    ∃ (T_reg : ℕ) (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        (∀ v : Fin N, (2 / 3 - ε / 100) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ)) →
        (∀ Q : Finset (Fin N), (1 / 3 - ε / 2) * (N : ℝ) ≤ (Q.card : ℝ) →
          ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ)) →
        let d : ℝ := ε / 200
        let δ : ℝ := min (ε / 200) (κ / 4)
        let θ : ℝ := κ / 4
        let η' : ℝ := min (θ * d / 4) (min (ε / 16) (δ ^ 2 / 32))
        ∃ (t t₀ : ℕ) (parts₀ : Fin t₀ → Finset (Fin N)) (R₀ : SimpleGraph (Fin t₀)),
          0 < t ∧ t ≤ T_reg ∧ 0 < t₀ ∧ t₀ ≤ t ∧ (1 - δ) * (t : ℝ) ≤ (t₀ : ℝ) ∧
          Pairwise (fun i j => Disjoint (parts₀ i) (parts₀ j)) ∧
          (∀ i : Fin t₀, (parts₀ i).Nonempty ∧ N / t ≤ (parts₀ i).card) ∧
          (∀ i j : Fin t₀, R₀.Adj i j →
            G.IsUniform η' (parts₀ i) (parts₀ j) ∧ d ≤ (G.edgeDensity (parts₀ i) (parts₀ j) : ℝ)) ∧
          (∀ v : Fin t₀, (2 / 3 - ε / 40) * (t₀ : ℝ) ≤ ((R₀.neighborFinset v).card : ℝ)) ∧
          (∀ I : Finset (Fin t₀), (∀ u ∈ I, ∀ v ∈ I, ¬ R₀.Adj u v) →
            (I.card : ℝ) ≤ (1 / 3 - 10 * (ε / 40)) * (t₀ : ℝ)) ∧
          (12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) / κ ≤ (N : ℝ)) := by
  let μ : ℝ := ε / 40
  let d : ℝ := ε / 200
  let δ : ℝ := min (ε / 200) (κ / 4)
  let θ : ℝ := κ / 4
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 / 100 := by dsimp only [μ]; linarith
  have hd0 : 0 < d := by positivity
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_ε : δ ≤ ε / 200 := min_le_left _ _
  have hδ_κ : δ ≤ κ / 4 := min_le_right _ _
  have hθ0 : 0 < θ := by positivity
  let η' : ℝ := min (θ * d / 4) (min (ε / 16) (δ ^ 2 / 32))
  have hη'0 : 0 < η' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη'_ε : η' ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hη'_δ : η' ≤ δ ^ 2 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  let l' : ℕ := max (⌈16 / ε⌉₊ + 1) (⌈16 / (δ ^ 2)⌉₊ + 1)
  have hl'1 : 1 ≤ l' := le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  have hl'_ε : 16 / ε ≤ (l' : ℝ) := by
    have h1 : ⌈16 / ε⌉₊ ≤ l' := le_trans (Nat.le_succ _) (le_max_left _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hl'_δ : 16 / (δ ^ 2) ≤ (l' : ℝ) := by
    have h1 : ⌈16 / (δ ^ 2)⌉₊ ≤ l' := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨T_reg, hlT, hbound_T⟩ : ∃ T_reg : ℕ, l' ≤ T_reg ∧ SzemerediRegularity.bound η' l' ≤ T_reg :=
    ⟨max l' (SzemerediRegularity.bound η' l'), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨N₀, hN₀_l', hN₀_2T, hN₀_δ, hN₀_ε, hN₀_κ⟩ : ∃ N₀ : ℕ,
      l' ≤ N₀ ∧ 2 * T_reg + 1 ≤ N₀ ∧
      ⌈8 * ((T_reg : ℝ) + 1) / δ⌉₊ ≤ N₀ ∧
      ⌈4 * (T_reg : ℝ) / ε⌉₊ ≤ N₀ ∧
      ⌈12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) / κ⌉₊ ≤ N₀ := by
    refine ⟨max l' (max (2 * T_reg + 1) (max (⌈8 * ((T_reg : ℝ) + 1) / δ⌉₊ + 1)
      (max (⌈4 * (T_reg : ℝ) / ε⌉₊ + 1) (⌈12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) / κ⌉₊ + 1)))),
      le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))),
      (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))⟩
  refine ⟨T_reg, N₀, fun N hN G _ hdeg hnonsparse => ?_⟩
  have hN_l' : l' ≤ N := hN₀_l'.trans hN
  have hN_2T : 2 * T_reg + 1 ≤ N := hN₀_2T.trans hN
  have hN_δ : 8 * ((T_reg : ℝ) + 1) / δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN₀_δ.trans hN)
  have hN_ε : 4 * (T_reg : ℝ) / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN₀_ε.trans hN)
  have hN_κ : 12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) / κ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN₀_κ.trans hN)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.zero_lt_one) (hl'1.trans hN_l')
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hUniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  obtain ⟨P, hP_eq, hP_l', hP_bound, hP_uni⟩ :=
    szemeredi_regularity G hη'0 (by simpa only [Fintype.card_fin] using hN_l')
  let t : ℕ := P.parts.card
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (hl'1.trans hP_l')
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have htT : t ≤ T_reg := hP_bound.trans hbound_T
  have htT_real : (t : ℝ) ≤ (T_reg : ℝ) := Nat.cast_le.mpr htT
  let e : Fin t ≃ P.parts := (Finset.equivFin P.parts).symm
  let parts : Fin t → Finset (Fin N) := fun i => (e i).1
  have hparts_mem : ∀ i : Fin t, parts i ∈ P.parts := fun i => (e i).2
  have hparts_ne : ∀ i : Fin t, (parts i).Nonempty :=
    fun i => P.nonempty_of_mem_parts (hparts_mem i)
  have hdisj : Pairwise fun i j => Disjoint (parts i) (parts j) := by
    intro i j hij
    exact P.disjoint (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  have hcov : ∀ x : Fin N, ∃ i : Fin t, x ∈ parts i := by
    intro x
    obtain ⟨V, hV, hxV⟩ := P.exists_mem (Finset.mem_univ x)
    exact ⟨e.symm ⟨V, hV⟩, by simpa [parts] using hxV⟩
  have hcard_parts : ∀ i : Fin t, N / t ≤ (parts i).card ∧ (parts i).card ≤ N / t + 1 := by
    intro i
    have h1 := hP_eq.average_le_card_part (e i).2
    have h2 := hP_eq.card_part_le_average_add_one (e i).2
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩
  let R : SimpleGraph (Fin t) :=
    { Adj := fun i j => i ≠ j ∧ G.IsUniform η' (parts i) (parts j) ∧
        d ≤ (G.edgeDensity (parts i) (parts j) : ℝ)
      symm := ⟨fun i j ⟨hne, hu, hd_ij⟩ =>
        ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩ }
  let U : Finset (Fin t) :=
    Finset.univ.filter fun i : Fin t =>
      (2 / 3 - ε / 100 - d - δ) * (t : ℝ) ≤ ((R.neighborFinset i).card : ℝ)
  let BadNonUni : Finset (Fin N × Fin N) :=
    (P.nonUniforms G η').biUnion fun uv => uv.1 ×ˢ uv.2
  let BadDiag : Finset (Fin N × Fin N) := P.parts.biUnion Finset.offDiag
  let BadSparse : Finset (Fin N × Fin N) :=
    (P.sparsePairs G d).biUnion fun uv => G.interedges uv.1 uv.2
  have h_nonuni : (BadNonUni.card : ℝ) ≤ 4 * η' * (N : ℝ) ^ 2 := by
    have h := hP_eq.sum_nonUniforms_lt (𝕜 := ℝ) hUniv_ne hη'0 hP_uni
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.le
  have h_diag_ε : (BadDiag.card : ℝ) ≤ (ε / 8) * (N : ℝ) ^ 2 := by
    have h4 : 4 / (ε / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (ε / 4) = 16 / ε := by ring
      rw [h16]; exact hl'_ε.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < ε / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_diag_δ : (BadDiag.card : ℝ) ≤ (δ ^ 2 / 8) * (N : ℝ) ^ 2 := by
    have h4 : 4 / (δ ^ 2 / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (δ ^ 2 / 4) = 16 / (δ ^ 2) := by ring
      rw [h16]; exact hl'_δ.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < δ ^ 2 / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_sparse : (BadSparse.card : ℝ) ≤ 4 * d * (N : ℝ) ^ 2 := by
    have h := hP_eq.card_interedges_sparsePairs_le (G := G) (𝕜 := ℝ) hd0.le
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h_bad_δ : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (δ ^ 2 / 4) * (N : ℝ) ^ 2 := by
    have hcu : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadNonUni BadDiag
    have h1 : 4 * η' * (N : ℝ) ^ 2 ≤ (δ ^ 2 / 8) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have h_bad_all_ε : (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
    have hcu : (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤
        (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) + (BadSparse.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1 : 4 * η' * (N : ℝ) ^ 2 ≤ (ε / 4) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 4 * d * (N : ℝ) ^ 2 ≤ (ε / 4) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith) (sq_nonneg _)
    linarith
  have h_t_δ : 8 * ((t : ℝ) + 1) ≤ δ * (N : ℝ) := by
    have h1 : 8 * ((T_reg : ℝ) + 1) ≤ (N : ℝ) * δ := (div_le_iff₀ hδ0).mp hN_δ
    linarith
  have h_t_ε : 4 * (t : ℝ) ≤ ε * (N : ℝ) := by
    have h1 : 4 * (T_reg : ℝ) ≤ (N : ℝ) * ε := (div_le_iff₀ hε0).mp hN_ε
    linarith
  have h_W_card : ((Finset.univ \ U).card : ℝ) ≤ δ * (t : ℝ) := by
    let W : Finset (Fin t) := Finset.univ \ U
    let B : Fin t → Finset (Fin N × Fin N) :=
      fun i => ((parts i) ×ˢ (Finset.univ : Finset (Fin N))) ∩ (BadNonUni ∪ BadDiag)
    have hB_sum : ∑ i ∈ W, ((B i).card : ℝ) ≤ (δ ^ 2 / 4) * (N : ℝ) ^ 2 := by
      have hdisjB : (W : Set (Fin t)).PairwiseDisjoint B := by
        intro i _ j _ hij
        change Disjoint (B i) (B j)
        rw [Finset.disjoint_left]
        intro p hpi hpj
        exact Finset.disjoint_left.mp (hdisj hij)
          (Finset.mem_product.mp (Finset.mem_inter.mp hpi).1).1
          (Finset.mem_product.mp (Finset.mem_inter.mp hpj).1).1
      have hsubB : W.biUnion B ⊆ BadNonUni ∪ BadDiag := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact (Finset.mem_inter.mp hpi).2
      have hcardB : ∑ i ∈ W, (B i).card ≤ (BadNonUni ∪ BadDiag).card := by
        rw [← Finset.card_biUnion hdisjB]
        exact Finset.card_le_card hsubB
      have hcast : ((∑ i ∈ W, (B i).card : ℕ) : ℝ) ≤ ((BadNonUni ∪ BadDiag).card : ℝ) :=
        Nat.cast_le.mpr hcardB
      push_cast at hcast
      exact hcast.trans h_bad_δ
    have hB_each : ∀ i ∈ W, (1 / 2) * δ * (N : ℝ) ^ 2 ≤ (t : ℝ) * ((B i).card : ℝ) := by
      intro i hiW
      have hi_notU : i ∉ U := (Finset.mem_sdiff.mp hiW).2
      have hdegR_lt : ((R.neighborFinset i).card : ℝ) < (2 / 3 - ε / 100 - d - δ) * (t : ℝ) := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_notU
        exact hi_notU
      have hdegR_eq : R.neighborFinset i = Finset.univ.filter fun j : Fin t =>
          i ≠ j ∧ G.IsUniform η' (e i).1 (e j).1 ∧ d ≤ (G.edgeDensity (e i).1 (e j).1 : ℝ) := by
        ext j; simp [SimpleGraph.mem_neighborFinset, R, parts]
      rw [hdegR_eq] at hdegR_lt
      exact regularity_bad_cluster_lb G P e ht_pos hε0 hε1 hd0 (by dsimp only [d]; linarith only [hε1])
        hδ0 hδ_ε (by linarith only [hδ_κ, hκ1]) hN_real_pos h_t_δ hdeg hdisj hcov hcard_parts i hdegR_lt
    have hsum_lo : (W.card : ℝ) * ((1 / 2) * δ * (N : ℝ) ^ 2) ≤
        (t : ℝ) * ∑ i ∈ W, ((B i).card : ℝ) := by
      rw [Finset.mul_sum]
      calc (W.card : ℝ) * ((1 / 2) * δ * (N : ℝ) ^ 2)
          = ∑ _i ∈ W, (1 / 2) * δ * (N : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ W, (t : ℝ) * ((B i).card : ℝ) := Finset.sum_le_sum hB_each
    have hsum_hi : (t : ℝ) * ∑ i ∈ W, ((B i).card : ℝ) ≤ (t : ℝ) * ((δ ^ 2 / 4) * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hB_sum ht_real_pos.le
    have hcomb : (W.card : ℝ) * ((1 / 2) * δ * (N : ℝ) ^ 2) ≤
        ((δ / 2) * (t : ℝ)) * ((1 / 2) * δ * (N : ℝ) ^ 2) := by
      have heq : (t : ℝ) * ((δ ^ 2 / 4) * (N : ℝ) ^ 2) =
          ((δ / 2) * (t : ℝ)) * ((1 / 2) * δ * (N : ℝ) ^ 2) := by ring
      linarith only [hsum_lo, hsum_hi, heq]
    have hpos_fac : (0 : ℝ) < (1 / 2) * δ * (N : ℝ) ^ 2 := by positivity
    have hW_half : (W.card : ℝ) ≤ (δ / 2) * (t : ℝ) := le_of_mul_le_mul_right hcomb hpos_fac
    have hδt : 0 < δ * (t : ℝ) := mul_pos hδ0 ht_real_pos
    linarith only [hW_half, hδt]
  have hU_card : (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) := by
    have hUW : U.card + (Finset.univ \ U).card = t := by
      rw [add_comm]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hUWR : (U.card : ℝ) + ((Finset.univ \ U).card : ℝ) = (t : ℝ) := by exact_mod_cast hUW
    linarith only [hUWR, h_W_card]
  let t₀ : ℕ := U.card
  have ht₀_pos : 0 < t₀ := by
    have h1 : (0 : ℝ) < (t₀ : ℝ) := by
      have h1d : 0 < 1 - δ := by linarith only [hδ_κ, hκ1]
      have hmul : 0 < (1 - δ) * (t : ℝ) := mul_pos h1d ht_real_pos
      linarith only [hU_card, hmul]
    exact Nat.cast_pos.mp h1
  have ht₀_le_t : t₀ ≤ t := (Finset.card_le_univ U).trans (by simp)
  let e₀ : Fin t₀ ≃ U := (Finset.equivFin U).symm
  let parts₀ : Fin t₀ → Finset (Fin N) := fun i => parts (e₀ i).1
  let R₀ : SimpleGraph (Fin t₀) :=
    { Adj := fun i j => R.Adj (e₀ i).1 (e₀ j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hR₀_deg : ∀ v : Fin t₀, (2 / 3 - μ) * (t₀ : ℝ) ≤ ((R₀.neighborFinset v).card : ℝ) := by
    intro v
    have hvU : (e₀ v).1 ∈ U := (e₀ v).2
    have hv_deg : (2 / 3 - ε / 100 - d - δ) * (t : ℝ) ≤ ((R.neighborFinset (e₀ v).1).card : ℝ) :=
      (Finset.mem_filter.mp hvU).2
    have hdeg_drop : (R.neighborFinset (e₀ v).1).card ≤
        (R₀.neighborFinset v).card + (Finset.univ \ U).card := by
      have hsub : R.neighborFinset (e₀ v).1 ⊆
          ((R₀.neighborFinset v).image fun j => (e₀ j).1) ∪ (Finset.univ \ U) := by
        intro w hw
        by_cases hwU : w ∈ U
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₀.symm ⟨w, hwU⟩, ?_, by simp⟩)
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          simpa [R₀] using hw
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le _))
    have hdeg_dropR : ((R.neighborFinset (e₀ v).1).card : ℝ) ≤
        ((R₀.neighborFinset v).card : ℝ) + ((Finset.univ \ U).card : ℝ) := by
      exact_mod_cast hdeg_drop
    have ht₀_tR : (t₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht₀_le_t
    have hμ_ge : ε / 100 + d + 2 * δ ≤ μ := by dsimp only [μ, d]; linarith only [hδ_ε]
    have hstep1 : (2 / 3 - μ) * (t₀ : ℝ) ≤ (2 / 3 - μ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left ht₀_tR (by linarith only [hμ1])
    have hstep2 : (2 / 3 - μ) * (t : ℝ) ≤ (2 / 3 - ε / 100 - d - 2 * δ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ_ge]) ht_real_pos.le
    linarith only [hv_deg, hdeg_dropR, h_W_card, hstep1, hstep2]
  have hR₀_ind : ∀ I : Finset (Fin t₀), (∀ u ∈ I, ∀ v ∈ I, ¬ R₀.Adj u v) →
      (I.card : ℝ) ≤ (1 / 3 - 10 * μ) * (t₀ : ℝ) := by
    intro I hI
    by_contra hgt
    push Not at hgt
    let Q : Finset (Fin N) := I.biUnion parts₀
    have hQ_disj : (I : Set (Fin t₀)).PairwiseDisjoint parts₀ := by
      intro a _ b _ hab
      exact hdisj fun h => hab (e₀.injective (Subtype.ext h))
    have hQ_card_eq : Q.card = ∑ i ∈ I, (parts₀ i).card := Finset.card_biUnion hQ_disj
    have hQ_ge : (1 / 3 - ε / 2) * (N : ℝ) ≤ (Q.card : ℝ) := by
      have h1 : I.card * (N / t) ≤ Q.card := by
        rw [hQ_card_eq]
        calc I.card * (N / t) = ∑ _i ∈ I, (N / t) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ I, (parts₀ i).card := Finset.sum_le_sum fun i _ => (hcard_parts (e₀ i).1).1
      have h2 : (N : ℝ) - (t : ℝ) ≤ (t : ℝ) * ((N / t : ℕ) : ℝ) := by
        have hdiv : N - t ≤ t * (N / t) := by
          have := Nat.div_add_mod N t
          have := Nat.mod_lt N ht_pos
          omega
        have hle : N ≤ t * (N / t) + t := by omega
        have hleR : (N : ℝ) ≤ (t : ℝ) * ((N / t : ℕ) : ℝ) + (t : ℝ) := by exact_mod_cast hle
        linarith only [hleR]
      have h1R : (I.card : ℝ) * ((N / t : ℕ) : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast h1
      have hQ_mul : (I.card : ℝ) * ((N : ℝ) - (t : ℝ)) ≤ (t : ℝ) * (Q.card : ℝ) := by
        have ha := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg I.card)
        have hb := mul_le_mul_of_nonneg_left h1R ht_real_pos.le
        linarith only [ha, hb]
      have hI_lo : (1 / 3 - ε / 4) * ((1 - δ) * (t : ℝ)) ≤ (I.card : ℝ) := by
        have h10μ : 10 * μ = ε / 4 := by dsimp only [μ]; ring
        rw [h10μ] at hgt
        have hc : 0 ≤ 1 / 3 - ε / 4 := by linarith only [hε1]
        have ha := mul_le_mul_of_nonneg_left hU_card hc
        linarith only [ha, hgt]
      have hprod : (1 / 3 - ε / 2) * (N : ℝ) * (t : ℝ) ≤
          (1 / 3 - ε / 4) * ((1 - δ) * (t : ℝ)) * ((N : ℝ) - (t : ℝ)) := by
        have hNt : (1 - ε / 4) * (N : ℝ) ≤ (N : ℝ) - (t : ℝ) := by linarith only [h_t_ε]
        have hcoef : (1 / 3 - ε / 2) ≤ (1 / 3 - ε / 4) * (1 - δ) * (1 - ε / 4) := by
          have hc1 : 1 - δ - ε / 4 ≤ (1 - δ) * (1 - ε / 4) := by
            have hδε : 0 ≤ δ * (ε / 4) := by positivity
            linarith only [hδε]
          have hc2 : (1 / 3 - ε / 4) * (1 - δ - ε / 4) ≤ (1 / 3 - ε / 4) * ((1 - δ) * (1 - ε / 4)) :=
            mul_le_mul_of_nonneg_left hc1 (by linarith only [hε1])
          have hc3 : 1 / 3 - ε / 2 ≤ (1 / 3 - ε / 4) * (1 - δ - ε / 4) := by
            nlinarith only [hδ_ε, hδ0, hε0, hε1]
          linarith only [hc2, hc3]
        have hstep1 : (1 / 3 - ε / 2) * (N : ℝ) ≤
            (1 / 3 - ε / 4) * (1 - δ) * ((1 - ε / 4) * (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcoef hN_real_pos.le
          linarith only [this]
        have hstep2 : (1 / 3 - ε / 4) * (1 - δ) * ((1 - ε / 4) * (N : ℝ)) ≤
            (1 / 3 - ε / 4) * (1 - δ) * ((N : ℝ) - (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hNt (mul_nonneg (by linarith only [hε1]) (by linarith only [hδ_ε, hε1]))
        have hstep3 := hstep1.trans hstep2
        have := mul_le_mul_of_nonneg_right hstep3 ht_real_pos.le
        linarith only [this]
      have hNt_nn : (0 : ℝ) ≤ (N : ℝ) - (t : ℝ) := by
        have h1 : (t : ℝ) ≤ (ε / 4) * (N : ℝ) := by linarith only [h_t_ε]
        nlinarith only [h1, hε1, hN_real_pos]
      have hQ_t : (1 / 3 - ε / 2) * (N : ℝ) * (t : ℝ) ≤ (t : ℝ) * (Q.card : ℝ) := by
        have ha := mul_le_mul_of_nonneg_right hI_lo hNt_nn
        linarith only [hprod, ha, hQ_mul]
      exact le_of_mul_le_mul_right (by linarith only [hQ_t]) ht_real_pos
    have hQ_edges := hnonsparse Q hQ_ge
    have hQ_sub : G.interedges Q Q ⊆ (BadNonUni ∪ BadDiag) ∪ BadSparse := by
      intro ⟨x, y⟩ hxy
      rw [SimpleGraph.mk_mem_interedges_iff] at hxy
      obtain ⟨hxQ, hyQ, hadj⟩ := hxy
      rcases Finset.mem_biUnion.mp hxQ with ⟨a, haI, hxa⟩
      rcases Finset.mem_biUnion.mp hyQ with ⟨b, hbI, hyb⟩
      have hnotR : ¬ R.Adj (e₀ a).1 (e₀ b).1 := hI a haI b hbI
      by_cases hab : (e₀ a).1 = (e₀ b).1
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨parts (e₀ a).1, hparts_mem _,
            Finset.mem_offDiag.mpr ⟨hxa, hab ▸ hyb, G.ne_of_adj hadj⟩⟩))
      · by_cases huni : G.IsUniform η' (parts (e₀ a).1) (parts (e₀ b).1)
        · have hd_lt : (G.edgeDensity (parts (e₀ a).1) (parts (e₀ b).1) : ℝ) < d := by
            by_contra hge
            exact hnotR ⟨hab, huni, le_of_not_gt hge⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(parts (e₀ a).1, parts (e₀ b).1), ?_,
            G.mk_mem_interedges_iff.mpr ⟨hxa, hyb, hadj⟩⟩)
          have hp_ne : parts (e₀ a).1 ≠ parts (e₀ b).1 :=
            fun h => hab (e.injective (Subtype.ext h))
          exact (P.mk_mem_sparsePairs G _ _ d).mpr ⟨hparts_mem _, hparts_mem _, hp_ne, hd_lt⟩
        · have hp_ne : parts (e₀ a).1 ≠ parts (e₀ b).1 :=
            fun h => hab (e.injective (Subtype.ext h))
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨(parts (e₀ a).1, parts (e₀ b).1),
              (P.mk_mem_nonUniforms G).mpr ⟨hparts_mem _, hparts_mem _, hp_ne, huni⟩,
              Finset.mem_product.mpr ⟨hxa, hyb⟩⟩))
    have hle : ((G.interedges Q Q).card : ℝ) ≤ (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hQ_sub)
    linarith only [hQ_edges, hle, h_bad_all_ε]
  exact ⟨t, t₀, parts₀, R₀, ht_pos, htT, ht₀_pos, ht₀_le_t, hU_card,
    fun i j hij => hdisj fun h => hij (e₀.injective (Subtype.ext h)),
    fun i => ⟨hparts_ne (e₀ i).1, (hcard_parts (e₀ i).1).1⟩,
    fun i j h => ⟨h.2.1, h.2.2⟩, fun v => by convert hR₀_deg v, hR₀_ind, hN_κ⟩

private lemma almost_triangle_tiling (ε κ : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        (∀ v : Fin N, (2 / 3 - ε / 100) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ)) →
        (∀ Q : Finset (Fin N), (1 / 3 - ε / 2) * (N : ℝ) ≤ (Q.card : ℝ) →
          ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ)) →
        ∃ (m : ℕ) (tr : Fin m × Fin 3 ↪ Fin N),
          (∀ i a b, a ≠ b → G.Adj (tr (i, a)) (tr (i, b))) ∧
          ((N : ℝ) - 3 * (m : ℝ) ≤ κ * (N : ℝ)) := by
  classical
  obtain ⟨T_reg, N₀, hreg⟩ := regularity_reduced_graph ε κ hε0 hε1 hκ0 hκ1
  refine ⟨N₀, fun N hN G _ hdeg hnonsparse => ?_⟩
  let μ : ℝ := ε / 40
  let d : ℝ := ε / 200
  let δ : ℝ := min (ε / 200) (κ / 4)
  let θ : ℝ := κ / 4
  let η' : ℝ := min (θ * d / 4) (min (ε / 16) (δ ^ 2 / 32))
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 / 100 := by dsimp only [μ]; linarith
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := by dsimp only [d]; linarith
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_κ : δ ≤ κ / 4 := min_le_right _ _
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hη'0 : 0 < η' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη'_θd : η' ≤ θ * d / 4 := min_le_left _ _
  obtain ⟨t, t₀, parts₀, R₀, ht_pos, htT, ht₀_pos, ht₀_le_t, hU_card, hdisj₀, hparts₀, hR₀_u,
    hR₀_deg, hR₀_ind, hN_κ⟩ := hreg N hN G hdeg hnonsparse
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have htT_real : (t : ℝ) ≤ (T_reg : ℝ) := Nat.cast_le.mpr htT
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 : 0 < 12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) / κ := by
      have hTpos : (0 : ℝ) < (T_reg : ℝ) := lt_of_lt_of_le ht_real_pos htT_real
      positivity
    linarith only [h1, hN_κ]
  obtain ⟨w, hw_nn, hw_supp, hw_sum⟩ :=
    exists_fractional_triangle_factor ht₀_pos R₀ hμ0 hμ1 hR₀_deg hR₀_ind
  let m_lo : ℕ := N / t
  let q : Finset (Fin t₀) → ℕ := fun T => ⌊(1 - θ) * w T * (m_lo : ℝ)⌋₊
  have htri_triple : ∀ T ∈ triFinset R₀,
      ∃ a b c : Fin t₀, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧
        R₀.Adj a b ∧ R₀.Adj a c ∧ R₀.Adj b c := by
    intro T hT
    have hT' := (Finset.mem_filter.mp hT).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT'.1
    exact ⟨a, b, c, hab, hac, hbc, rfl,
      hT'.2 a (by simp) b (by simp) hab,
      hT'.2 a (by simp) c (by simp) hac,
      hT'.2 b (by simp) c (by simp) hbc⟩
  let pickTri : Finset (Fin t₀) → Fin t₀ × Fin t₀ × Fin t₀ := fun T =>
    if hT : T ∈ triFinset R₀ then
      let h := htri_triple T hT
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
    else (⟨0, ht₀_pos⟩, ⟨0, ht₀_pos⟩, ⟨0, ht₀_pos⟩)
  have hpickTri : ∀ T (hT : T ∈ triFinset R₀),
      let tr := pickTri T
      tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 ∧
      T = {tr.1, tr.2.1, tr.2.2} ∧
      R₀.Adj tr.1 tr.2.1 ∧ R₀.Adj tr.1 tr.2.2 ∧ R₀.Adj tr.2.1 tr.2.2 := by
    intro T hT
    simp only [pickTri, dif_pos hT]
    exact (htri_triple T hT).choose_spec.choose_spec.choose_spec
  let L : List (Fin t₀ × Fin t₀ × Fin t₀) :=
    (triFinset R₀).toList.flatMap fun T => List.replicate (q T) (pickTri T)
  have hL_tri : ∀ tr ∈ L, tr.1 ≠ tr.2.1 ∧ tr.1 ≠ tr.2.2 ∧ tr.2.1 ≠ tr.2.2 ∧
      R₀.Adj tr.1 tr.2.1 ∧ R₀.Adj tr.1 tr.2.2 ∧ R₀.Adj tr.2.1 tr.2.2 := by
    intro tr htr
    rw [List.mem_flatMap] at htr
    obtain ⟨T, hT, hrep⟩ := htr
    rw [Finset.mem_toList] at hT
    rw [List.mem_replicate] at hrep
    rw [hrep.2]
    have h := hpickTri T hT
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hsum_toList : ∀ (s : Finset (Finset (Fin t₀))) (f : Finset (Fin t₀) → ℕ),
      (s.toList.map f).sum = ∑ T ∈ s, f T := fun s f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  have hL_count : ∀ v : Fin t₀,
      L.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) =
        ∑ T ∈ triFinset R₀, if v ∈ T then q T else 0 := by
    intro v
    simp only [L, List.countP_flatMap]
    rw [← hsum_toList (triFinset R₀) (fun T => if v ∈ T then q T else 0)]
    congr 1
    refine List.map_congr_left fun T hT => ?_
    dsimp only [Function.comp_apply]
    rw [List.countP_replicate]
    have hT' : T ∈ triFinset R₀ := Finset.mem_toList.mp hT
    have hTeq := (hpickTri T hT').2.2.2.1
    have hiff : ((pickTri T).1 = v ∨ (pickTri T).2.1 = v ∨ (pickTri T).2.2 = v) ↔ v ∈ T := by
      conv_rhs => rw [hTeq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (h | h | h) <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm); exact Or.inr (Or.inr h.symm)])
    by_cases hv : v ∈ T
    · simp [hv, hiff.mpr hv]
    · simp [hv, mt hiff.mp hv]
  have hL_cap : ∀ v : Fin t₀,
      ((L.countP (fun tr => decide (tr.1 = v ∨ tr.2.1 = v ∨ tr.2.2 = v)) : ℕ) : ℝ) ≤
        (1 - θ) * ((parts₀ v).card : ℝ) := by
    intro v
    rw [hL_count v, Nat.cast_sum]
    have hle1 : ∑ T ∈ triFinset R₀, ((if v ∈ T then q T else 0 : ℕ) : ℝ) ≤
        ∑ T ∈ triFinset R₀, (1 - θ) * (m_lo : ℝ) * (if v ∈ T then w T else 0) := by
      refine Finset.sum_le_sum fun T _ => ?_
      split_ifs
      · have hq_le : (q T : ℝ) ≤ (1 - θ) * w T * (m_lo : ℝ) :=
          Nat.floor_le (mul_nonneg (mul_nonneg (by linarith only [hθ1]) (hw_nn T)) (Nat.cast_nonneg _))
        linarith
      · simp
    rw [← Finset.mul_sum, hw_sum v, mul_one] at hle1
    have hmlo_le : (m_lo : ℝ) ≤ ((parts₀ v).card : ℝ) :=
      Nat.cast_le.mpr (hparts₀ v).2
    nlinarith only [hle1, hmlo_le, hθ1]
  have hne₀ : ∀ i : Fin t₀, (parts₀ i).Nonempty := fun i => (hparts₀ i).1
  obtain ⟨f, hf_adj, _⟩ := extract_triangles_from_list G R₀ parts₀ hdisj₀ hne₀
    hη'0 hd0 hθ0 hθ1 hd1 hη'_θd hR₀_u L hL_tri hL_cap
  refine ⟨L.length, f, hf_adj, ?_⟩
  have hL_len : L.length = ∑ T ∈ triFinset R₀, q T := by
    simp only [L, List.length_flatMap, List.length_replicate]
    exact hsum_toList (triFinset R₀) q
  have h3w_sum : ∑ T ∈ triFinset R₀, 3 * w T = (t₀ : ℝ) := by
    have h1 : ∑ T ∈ triFinset R₀, 3 * w T =
        ∑ T ∈ triFinset R₀, ∑ i : Fin t₀, (if i ∈ T then w T else 0) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, (Finset.mem_filter.mp hT).2.1]
      norm_num
    rw [h1, Finset.sum_comm]
    simp_rw [hw_sum]
    simp
  have htri_card : ((triFinset R₀).card : ℝ) ≤ (t₀ : ℝ) ^ 3 := by
    have hsub : triFinset R₀ ⊆ Finset.univ.powersetCard 3 := by
      intro T hT
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hT).2.1⟩
    have hle : (triFinset R₀).card ≤ t₀.choose 3 := by
      simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card hsub
    have hch : t₀.choose 3 ≤ t₀ ^ 3 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow t₀ 3)
    exact_mod_cast hle.trans hch
  have h3m_ge : (1 - θ) * (m_lo : ℝ) * (t₀ : ℝ) - 3 * ((triFinset R₀).card : ℝ) ≤
      3 * (L.length : ℝ) := by
    rw [hL_len, Nat.cast_sum, Finset.mul_sum]
    have hstep : ∑ T ∈ triFinset R₀, (3 * ((1 - θ) * w T * (m_lo : ℝ)) - 3) ≤
        ∑ T ∈ triFinset R₀, 3 * (q T : ℝ) := by
      refine Finset.sum_le_sum fun T _ => ?_
      have hfl : (1 - θ) * w T * (m_lo : ℝ) - 1 < (q T : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith
    have hsum_lhs : ∑ T ∈ triFinset R₀, (3 * ((1 - θ) * w T * (m_lo : ℝ)) - 3) =
        (1 - θ) * (m_lo : ℝ) * (∑ T ∈ triFinset R₀, 3 * w T) - 3 * ((triFinset R₀).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T _ => by ring
      · ring
    rw [hsum_lhs, h3w_sum] at hstep
    exact hstep
  have hmlo_real : (N : ℝ) / (t : ℝ) - 1 ≤ (m_lo : ℝ) := by
    have hdiv : N - t ≤ t * m_lo := by
      dsimp only [m_lo]
      have := Nat.div_add_mod N t
      have := Nat.mod_lt N ht_pos
      omega
    have hle : N ≤ t * m_lo + t := by omega
    have hleR : (N : ℝ) ≤ (t : ℝ) * (m_lo : ℝ) + (t : ℝ) := by exact_mod_cast hle
    rw [sub_le_iff_le_add, div_le_iff₀ ht_real_pos]
    linarith
  have ht₀_m : (1 - δ) * (N : ℝ) - (t₀ : ℝ) ≤ (m_lo : ℝ) * (t₀ : ℝ) := by
    have h1 : ((N : ℝ) / (t : ℝ) - 1) * (t₀ : ℝ) ≤ (m_lo : ℝ) * (t₀ : ℝ) :=
      mul_le_mul_of_nonneg_right hmlo_real (Nat.cast_nonneg _)
    have h2 : (1 - δ) * (N : ℝ) ≤ (N : ℝ) / (t : ℝ) * (t₀ : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht_real_pos]
      have := mul_le_mul_of_nonneg_left hU_card hN_real_pos.le
      linarith
    linarith
  have herr_κ : (t₀ : ℝ) + 3 * (t₀ : ℝ) ^ 3 ≤ (κ / 12) * (N : ℝ) := by
    have ht₀_T : (t₀ : ℝ) ≤ (T_reg : ℝ) := (Nat.cast_le.mpr ht₀_le_t).trans htT_real
    have h1 : 12 * ((T_reg : ℝ) + 3 * (T_reg : ℝ) ^ 3) ≤ (N : ℝ) * κ := (div_le_iff₀ hκ0).mp hN_κ
    have h2 : (t₀ : ℝ) ^ 3 ≤ (T_reg : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht₀_T 3
    linarith
  have hprod_lo : (1 - κ) * (N : ℝ) ≤
      (1 - θ) * ((1 - δ) * (N : ℝ) - (t₀ : ℝ)) - 3 * (t₀ : ℝ) ^ 3 := by
    have h1 : (1 - θ) * (1 - δ) ≥ 1 - θ - δ := by nlinarith [hθ0, hδ0]
    have h2 : (1 - θ) * (1 - δ) * (N : ℝ) ≥ (1 - θ - δ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hN_real_pos.le
    have h3 : (1 - θ) * (t₀ : ℝ) ≤ (t₀ : ℝ) := by nlinarith [hθ0]
    dsimp only [θ] at h2 h3 ⊢
    nlinarith [h2, h3, hδ_κ, herr_κ, hκ0, hN_real_pos]
  nlinarith [h3m_ge, ht₀_m, htri_card, hprod_lo, hθ1]

/-! ### Section 3: 9-vertex absorbing lemma and exact triangle factor -/

private def ValidAbs {N : ℕ} (G : SimpleGraph (Fin N)) (a : Fin 9 → Fin N) : Prop :=
  Function.Injective a ∧
  G.Adj (a 0) (a 1) ∧ G.Adj (a 0) (a 2) ∧ G.Adj (a 1) (a 2) ∧
  G.Adj (a 0) (a 3) ∧ G.Adj (a 0) (a 4) ∧ G.Adj (a 3) (a 4) ∧
  G.Adj (a 1) (a 5) ∧ G.Adj (a 1) (a 6) ∧ G.Adj (a 5) (a 6) ∧
  G.Adj (a 2) (a 7) ∧ G.Adj (a 2) (a 8) ∧ G.Adj (a 7) (a 8)

private def Absorbs {N : ℕ} (G : SimpleGraph (Fin N)) (x y z : Fin N) (a : Fin 9 → Fin N) : Prop :=
  ValidAbs G a ∧
  G.Adj x (a 3) ∧ G.Adj x (a 4) ∧
  G.Adj y (a 5) ∧ G.Adj y (a 6) ∧
  G.Adj z (a 7) ∧ G.Adj z (a 8)

private lemma card_interedges_sdiff_ge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hN_ge : 28 / ε ≤ (N : ℝ))
    (Q F : Finset (Fin N)) (hF : F.card ≤ 7)
    (hQ : ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ)) :
    (ε / 2) * (N : ℝ) ^ 2 ≤ ((G.interedges (Q \ F) (Q \ F)).card : ℝ) := by
  have hsub : G.interedges Q Q ⊆
      G.interedges (Q \ F) (Q \ F) ∪ (F ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ F) := by
    intro ⟨a, b⟩ hab
    rw [SimpleGraph.mk_mem_interedges_iff] at hab
    by_cases ha : a ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩))
    · by_cases hb : b ∈ F
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (G.mk_mem_interedges_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hab.1, ha⟩,
            Finset.mem_sdiff.mpr ⟨hab.2.1, hb⟩, hab.2.2⟩))
  have hcard : (G.interedges Q Q).card ≤
      (G.interedges (Q \ F) (Q \ F)).card + F.card * N + N * F.card := by
    have h1 := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin] using h1
  have hcardR : ((G.interedges Q Q).card : ℝ) ≤
      ((G.interedges (Q \ F) (Q \ F)).card : ℝ) + 2 * (F.card : ℝ) * (N : ℝ) := by
    have : ((G.interedges Q Q).card : ℝ) ≤
        ((G.interedges (Q \ F) (Q \ F)).card : ℝ) + (F.card : ℝ) * (N : ℝ) + (N : ℝ) * (F.card : ℝ) := by
      exact_mod_cast hcard
    linarith only [this]
  have hFR : (F.card : ℝ) ≤ 7 := by exact_mod_cast hF
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have h14N : 14 * (N : ℝ) ≤ (ε / 2) * (N : ℝ) ^ 2 := by
    have h1 : 28 ≤ (N : ℝ) * ε := (div_le_iff₀ hε0).mp hN_ge
    have h2 : 14 ≤ (ε / 2) * (N : ℝ) := by linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_right h2 hN_pos.le
    linarith only [h3]
  have h2FN : 2 * (F.card : ℝ) * (N : ℝ) ≤ 14 * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hFR hN_pos.le
    linarith only [h1]
  linarith only [hQ, hcardR, h14N, h2FN]

private lemma vec9_injective {α : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 v8 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (h34 : v3 ≠ v4) (h3 : v3 ∉ ({v0, v1, v2} : Finset α)) (h4 : v4 ∉ ({v0, v1, v2} : Finset α))
    (h56 : v5 ≠ v6) (h5 : v5 ∉ ({v0, v1, v2, v3, v4} : Finset α)) (h6 : v6 ∉ ({v0, v1, v2, v3, v4} : Finset α))
    (h78 : v7 ≠ v8) (h7 : v7 ∉ ({v0, v1, v2, v3, v4, v5, v6} : Finset α))
    (h8 : v8 ∉ ({v0, v1, v2, v3, v4, v5, v6} : Finset α)) :
    Function.Injective ![v0, v1, v2, v3, v4, v5, v6, v7, v8] := by
  have hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8] : List α).Nodup := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3 h4 h5 h6 h7 h8
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨h01, h02, Ne.symm h3.1, Ne.symm h4.1, Ne.symm h5.1, Ne.symm h6.1, Ne.symm h7.1, Ne.symm h8.1⟩,
      ⟨h12, Ne.symm h3.2.1, Ne.symm h4.2.1, Ne.symm h5.2.1, Ne.symm h6.2.1, Ne.symm h7.2.1, Ne.symm h8.2.1⟩,
      ⟨Ne.symm h3.2.2, Ne.symm h4.2.2, Ne.symm h5.2.2.1, Ne.symm h6.2.2.1, Ne.symm h7.2.2.1, Ne.symm h8.2.2.1⟩,
      ⟨h34, Ne.symm h5.2.2.2.1, Ne.symm h6.2.2.2.1, Ne.symm h7.2.2.2.1, Ne.symm h8.2.2.2.1⟩,
      ⟨Ne.symm h5.2.2.2.2, Ne.symm h6.2.2.2.2, Ne.symm h7.2.2.2.2.1, Ne.symm h8.2.2.2.2.1⟩,
      ⟨h56, Ne.symm h7.2.2.2.2.2.1, Ne.symm h8.2.2.2.2.2.1⟩,
      ⟨Ne.symm h7.2.2.2.2.2.2, Ne.symm h8.2.2.2.2.2.2⟩,
      ⟨h78, not_false⟩⟩
  have hget : ∀ i : Fin 9, ![v0, v1, v2, v3, v4, v5, v6, v7, v8] i =
      ([v0, v1, v2, v3, v4, v5, v6, v7, v8] : List α)[i.1]'(by simp) := fun i => by
    fin_cases i <;> rfl
  intro i j hij
  rw [hget i, hget j] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private lemma count_absorbers_ge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) (hN_ge : 28 / ε ≤ (N : ℝ))
    (hdeg : ∀ v : Fin N, (2 / 3 - ε / 200) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ))
    (hnonsparse : ∀ Q : Finset (Fin N), (1 / 3 - (3 / 5) * ε) * (N : ℝ) ≤ (Q.card : ℝ) →
      ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ))
    (x y z : Fin N) :
    (ε ^ 4 / 8) * (N : ℝ) ^ 9 ≤ ((Finset.univ.filter fun a : Fin 9 → Fin N => Absorbs G x y z a).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  -- Helper: number of edges in (N(p) ∩ N(q)) \ F for |F| ≤ 7
  have hpair_edges : ∀ (p q : Fin N) (F : Finset (Fin N)), F.card ≤ 7 →
      (ε / 2) * (N : ℝ) ^ 2 ≤
        ((G.interedges ((G.neighborFinset p ∩ G.neighborFinset q) \ F)
          ((G.neighborFinset p ∩ G.neighborFinset q) \ F)).card : ℝ) := by
    intro p q F hF
    apply card_interedges_sdiff_ge G hε0 hN_ge _ F hF
    apply hnonsparse
    have hcu := Finset.card_union_add_card_inter (G.neighborFinset p) (G.neighborFinset q)
    have hule : (G.neighborFinset p ∪ G.neighborFinset q).card ≤ N :=
      (Finset.card_le_univ _).trans (by simp)
    have hcuR : ((G.neighborFinset p ∪ G.neighborFinset q).card : ℝ) +
        ((G.neighborFinset p ∩ G.neighborFinset q).card : ℝ) =
        ((G.neighborFinset p).card : ℝ) + ((G.neighborFinset q).card : ℝ) := by exact_mod_cast hcu
    have huleR : ((G.neighborFinset p ∪ G.neighborFinset q).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hule
    have hp := hdeg p
    have hq := hdeg q
    have hεN : 0 ≤ ε * (N : ℝ) := by positivity
    linarith only [hcuR, huleR, hp, hq, hεN]
  -- Count ordered triangles (u, v, w)
  let Tri : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.biUnion fun u =>
      (G.interedges (G.neighborFinset u) (G.neighborFinset u)).image fun vw => (u, vw.1, vw.2)
  have hTri_card : ε * (N : ℝ) ^ 3 ≤ (Tri.card : ℝ) := by
    have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
        (fun u => (G.interedges (G.neighborFinset u) (G.neighborFinset u)).image fun vw => (u, vw.1, vw.2)) := by
      intro u₁ _ u₂ _ hu
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨_, _, h2⟩
      exact hu (congrArg Prod.fst h2).symm
    have hcard_eq : Tri.card = ∑ u : Fin N, (G.interedges (G.neighborFinset u) (G.neighborFinset u)).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.card_image_of_injective _ fun _ _ h =>
        Prod.ext (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h)
    rw [hcard_eq, Nat.cast_sum]
    calc ε * (N : ℝ) ^ 3 = ∑ _u : Fin N, ε * (N : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u : Fin N, ((G.interedges (G.neighborFinset u) (G.neighborFinset u)).card : ℝ) := by
          refine Finset.sum_le_sum fun u _ => (hnonsparse (G.neighborFinset u) ?_).le
          have hu := hdeg u
          have hεN : 0 ≤ ε * (N : ℝ) := by positivity
          linarith only [hu, hεN, hN_pos]
  -- Build a finset of valid 9-tuples sequentially using sigma types
  let E1 (t : Fin N × Fin N × Fin N) : Finset (Fin N × Fin N) :=
    G.interedges ((G.neighborFinset x ∩ G.neighborFinset t.1) \ {t.1, t.2.1, t.2.2})
      ((G.neighborFinset x ∩ G.neighborFinset t.1) \ {t.1, t.2.1, t.2.2})
  let E2 (t : Fin N × Fin N × Fin N) (p1 : Fin N × Fin N) : Finset (Fin N × Fin N) :=
    G.interedges ((G.neighborFinset y ∩ G.neighborFinset t.2.1) \ {t.1, t.2.1, t.2.2, p1.1, p1.2})
      ((G.neighborFinset y ∩ G.neighborFinset t.2.1) \ {t.1, t.2.1, t.2.2, p1.1, p1.2})
  let E3 (t : Fin N × Fin N × Fin N) (p1 p2 : Fin N × Fin N) : Finset (Fin N × Fin N) :=
    G.interedges ((G.neighborFinset z ∩ G.neighborFinset t.2.2) \
        {t.1, t.2.1, t.2.2, p1.1, p1.2, p2.1, p2.2})
      ((G.neighborFinset z ∩ G.neighborFinset t.2.2) \
        {t.1, t.2.1, t.2.2, p1.1, p1.2, p2.1, p2.2})
  let mkTuple : (Fin N × Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) →
      (Fin 9 → Fin N) :=
    fun ⟨⟨u, v, w⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ => ![u, v, w, a1, b1, a2, b2, a3, b3]
  have hmk_inj : Function.Injective mkTuple := by
    rintro ⟨⟨u, v, w⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
      ⟨⟨u', v', w'⟩, ⟨a1', b1'⟩, ⟨a2', b2'⟩, ⟨a3', b3'⟩⟩ h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
    have h6 := congrFun h 6; have h7 := congrFun h 7; have h8 := congrFun h 8
    simp only [mkTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
    rfl
  let Big : Finset ((Fin N × Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N)) :=
    Tri.biUnion fun t =>
      (E1 t).biUnion fun p1 =>
        (E2 t p1).biUnion fun p2 =>
          (E3 t p1 p2).image fun p3 => (t, p1, p2, p3)
  have hBig_sub : Big.image mkTuple ⊆ Finset.univ.filter fun a : Fin 9 → Fin N => Absorbs G x y z a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨q9, hmem, rfl⟩
    simp only [Big, Finset.mem_biUnion, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨u, v, w⟩, ht, ⟨a1, b1⟩, hp1, ⟨a2, b2⟩, hp2, ⟨a3, b3⟩, hp3, rfl⟩
    simp only [Tri, Finset.mem_biUnion, Finset.mem_image] at ht
    rcases ht with ⟨u', -, ⟨v', w'⟩, hvw, hteq⟩
    have hu' : u = u' := (congrArg Prod.fst hteq).symm
    have hv' : v = v' := (congrArg (fun p => p.2.1) hteq).symm
    have hw' : w = w' := (congrArg (fun p => p.2.2) hteq).symm
    rw [hu', hv', hw'] at hp1 hp2 hp3 ⊢
    rw [SimpleGraph.mk_mem_interedges_iff] at hvw hp1 hp2 hp3
    have hp1a := hp1.1; have hp1b := hp1.2.1
    have hp2a := hp2.1; have hp2b := hp2.2.1
    have hp3a := hp3.1; have hp3b := hp3.2.1
    rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp1a hp1b hp2a hp2b hp3a hp3b
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hvw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨⟨?_, hvw.1, hvw.2.1, hvw.2.2, hp1a.1.2, hp1b.1.2, hp1.2.2,
      hp2a.1.2, hp2b.1.2, hp2.2.2, hp3a.1.2, hp3b.1.2, hp3.2.2⟩,
      hp1a.1.1, hp1b.1.1, hp2a.1.1, hp2b.1.1, hp3a.1.1, hp3b.1.1⟩
    exact vec9_injective (G.ne_of_adj hvw.1) (G.ne_of_adj hvw.2.1) (G.ne_of_adj hvw.2.2)
      (G.ne_of_adj hp1.2.2) (by simpa using hp1a.2) (by simpa using hp1b.2)
      (G.ne_of_adj hp2.2.2) (by simpa using hp2a.2) (by simpa using hp2b.2)
      (G.ne_of_adj hp3.2.2) (by simpa using hp3a.2) (by simpa using hp3b.2)
  have hBig_card : Big.card =
      ∑ t ∈ Tri, ∑ p1 ∈ E1 t, ∑ p2 ∈ E2 t p1, (E3 t p1 p2).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun p2 _ => ?_
          exact Finset.card_image_of_injective _ fun _ _ h => congrArg (fun q => q.2.2.2) h
        · intro p2 _ p2' _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, h2⟩
          exact hne (congrArg (fun q => q.2.2.1) h2).symm
      · intro p1 _ p1' _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_biUnion.mp hz1 with ⟨_, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨_, _, h2⟩
        exact hne (congrArg (fun q => q.2.1) h2).symm
    · intro t _ t' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz1 with ⟨_, _, hz1'⟩
      rcases Finset.mem_biUnion.mp hz1' with ⟨_, _, hz1''⟩
      rcases Finset.mem_image.mp hz1'' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hz2 with ⟨_, _, hz2'⟩
      rcases Finset.mem_biUnion.mp hz2' with ⟨_, _, hz2''⟩
      rcases Finset.mem_image.mp hz2'' with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  have hBig_lo : (ε ^ 4 / 8) * (N : ℝ) ^ 9 ≤ (Big.card : ℝ) := by
    rw [hBig_card]; push_cast
    have hE3 : ∀ t p1 p2, (ε / 2) * (N : ℝ) ^ 2 ≤ ((E3 t p1 p2).card : ℝ) := fun t p1 p2 =>
      hpair_edges z t.2.2 _ (by
        have h1 := Finset.card_insert_le t.1 {t.2.1, t.2.2, p1.1, p1.2, p2.1, p2.2}
        have h2 := Finset.card_insert_le t.2.1 {t.2.2, p1.1, p1.2, p2.1, p2.2}
        have h3 := Finset.card_insert_le t.2.2 {p1.1, p1.2, p2.1, p2.2}
        have h4 := Finset.card_insert_le p1.1 {p1.2, p2.1, p2.2}
        have h5 := Finset.card_insert_le p1.2 {p2.1, p2.2}
        have h6 := Finset.card_insert_le p2.1 {p2.2}
        have h7 : ({p2.2} : Finset (Fin N)).card = 1 := Finset.card_singleton _
        omega)
    have hE2 : ∀ t p1, (ε / 2) * (N : ℝ) ^ 2 ≤ ((E2 t p1).card : ℝ) := fun t p1 =>
      hpair_edges y t.2.1 _ (by
        have h1 := Finset.card_insert_le t.1 {t.2.1, t.2.2, p1.1, p1.2}
        have h2 := Finset.card_insert_le t.2.1 {t.2.2, p1.1, p1.2}
        have h3 := Finset.card_insert_le t.2.2 {p1.1, p1.2}
        have h4 := Finset.card_insert_le p1.1 {p1.2}
        have h5 : ({p1.2} : Finset (Fin N)).card = 1 := Finset.card_singleton _
        omega)
    have hE1 : ∀ t, (ε / 2) * (N : ℝ) ^ 2 ≤ ((E1 t).card : ℝ) := fun t =>
      hpair_edges x t.1 _ (by
        have h1 := Finset.card_insert_le t.1 {t.2.1, t.2.2}
        have h2 := Finset.card_insert_le t.2.1 {t.2.2}
        have h3 : ({t.2.2} : Finset (Fin N)).card = 1 := Finset.card_singleton _
        omega)
    have hstep1 : ∀ t p1, ((ε / 2) * (N : ℝ) ^ 2) ^ 2 ≤
        ∑ p2 ∈ E2 t p1, ((E3 t p1 p2).card : ℝ) := fun t p1 => by
      calc ((ε / 2) * (N : ℝ) ^ 2) ^ 2
          ≤ ((E2 t p1).card : ℝ) * ((ε / 2) * (N : ℝ) ^ 2) := by
            have := mul_le_mul_of_nonneg_right (hE2 t p1) (by positivity : 0 ≤ (ε / 2) * (N : ℝ) ^ 2)
            linarith only [this]
        _ = ∑ _p2 ∈ E2 t p1, (ε / 2) * (N : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p2 ∈ E2 t p1, ((E3 t p1 p2).card : ℝ) := Finset.sum_le_sum fun p2 _ => hE3 t p1 p2
    have hstep2 : ∀ t, ((ε / 2) * (N : ℝ) ^ 2) ^ 3 ≤
        ∑ p1 ∈ E1 t, ∑ p2 ∈ E2 t p1, ((E3 t p1 p2).card : ℝ) := fun t => by
      calc ((ε / 2) * (N : ℝ) ^ 2) ^ 3
          ≤ ((E1 t).card : ℝ) * ((ε / 2) * (N : ℝ) ^ 2) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (hE1 t) (by positivity : 0 ≤ ((ε / 2) * (N : ℝ) ^ 2) ^ 2)
            linarith only [this]
        _ = ∑ _p1 ∈ E1 t, ((ε / 2) * (N : ℝ) ^ 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p1 ∈ E1 t, ∑ p2 ∈ E2 t p1, ((E3 t p1 p2).card : ℝ) :=
            Finset.sum_le_sum fun p1 _ => hstep1 t p1
    calc (ε ^ 4 / 8) * (N : ℝ) ^ 9
        = (ε * (N : ℝ) ^ 3) * ((ε / 2) * (N : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (Tri.card : ℝ) * ((ε / 2) * (N : ℝ) ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_right hTri_card (by positivity)
      _ = ∑ _t ∈ Tri, ((ε / 2) * (N : ℝ) ^ 2) ^ 3 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Tri, ∑ p1 ∈ E1 t, ∑ p2 ∈ E2 t p1, ((E3 t p1 p2).card : ℝ) :=
          Finset.sum_le_sum fun t _ => hstep2 t
  have hle : (Big.card : ℝ) ≤ ((Finset.univ.filter fun a : Fin 9 → Fin N => Absorbs G x y z a).card : ℝ) := by
    rw [← Finset.card_image_of_injective Big hmk_inj]
    exact Nat.cast_le.mpr (Finset.card_le_card hBig_sub)
  exact hBig_lo.trans hle

private lemma chernoff_lower_tail {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (M : ℕ) (S : Finset α) {c : ℝ}
    (hc0 : 0 < c) (hSc : c * (Fintype.card α : ℝ) ≤ (S.card : ℝ)) :
    (((Finset.univ : Finset (Fin M → α)).filter fun ω =>
        (((Finset.univ.filter fun j : Fin M => ω j ∈ S).card : ℕ) : ℝ) ≤ (c / 4) * (M : ℝ)).card : ℝ) ≤
      ((Fintype.card α : ℝ) ^ M) * Real.exp (-(c / 4) * (M : ℝ)) := by
  let Bad : Finset (Fin M → α) := Finset.univ.filter fun ω =>
    (((Finset.univ.filter fun j : Fin M => ω j ∈ S).card : ℕ) : ℝ) ≤ (c / 4) * (M : ℝ)
  have hexp_eval : ∑ ω : Fin M → α,
      (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) =
      (((S.card : ℝ) * Real.exp (-1) + ((Fintype.card α : ℝ) - (S.card : ℝ))) ^ M) := by
    have hpt : ∀ ω : Fin M → α,
        (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) =
          ∏ j : Fin M, (if ω j ∈ S then Real.exp (-1) else 1) := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (a : α) => if a ∈ S then Real.exp (-1) else (1 : ℝ))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have h1 : (Finset.univ.filter fun a : α => a ∈ S) = S := by ext a; simp
    have h2 : (Finset.univ.filter fun a : α => a ∉ S).card + S.card = Fintype.card α := by
      have hsd : (Finset.univ.filter fun a : α => a ∉ S) = Finset.univ \ S := by ext a; simp
      rw [hsd]
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [h1]
    have h2R : ((Finset.univ.filter fun a : α => a ∉ S).card : ℝ) + (S.card : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast h2
    linarith only [h2R]
  have he_inv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith only [this]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity : (0 : ℝ) < 1 / 2)]
    linarith only [h2]
  have hbase_le : (S.card : ℝ) * Real.exp (-1) + ((Fintype.card α : ℝ) - (S.card : ℝ)) ≤
      (Fintype.card α : ℝ) * Real.exp (-(c / 2)) := by
    have h1 : (S.card : ℝ) * Real.exp (-1) + ((Fintype.card α : ℝ) - (S.card : ℝ)) ≤
        (Fintype.card α : ℝ) - (S.card : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left he_inv (Nat.cast_nonneg S.card)
      linarith only [this]
    have h2 : (Fintype.card α : ℝ) - (S.card : ℝ) / 2 ≤ (Fintype.card α : ℝ) * (1 - c / 2) := by
      linarith only [hSc]
    have h3 : 1 - c / 2 ≤ Real.exp (-(c / 2)) := by
      have := Real.add_one_le_exp (-(c / 2))
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Fintype.card α))
    linarith only [h1, h2, h4]
  have hbase_nn : 0 ≤ (S.card : ℝ) * Real.exp (-1) + ((Fintype.card α : ℝ) - (S.card : ℝ)) := by
    have hle : (S.card : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Finset.card_le_univ S
    have hpos : 0 ≤ (S.card : ℝ) * Real.exp (-1) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith only [hle, hpos]
  have hsum_hi : ∑ ω : Fin M → α,
      (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) ≤
      ((Fintype.card α : ℝ) ^ M) * Real.exp (-(c / 2) * (M : ℝ)) := by
    rw [hexp_eval]
    calc ((S.card : ℝ) * Real.exp (-1) + ((Fintype.card α : ℝ) - (S.card : ℝ))) ^ M
        ≤ ((Fintype.card α : ℝ) * Real.exp (-(c / 2))) ^ M := pow_le_pow_left₀ hbase_nn hbase_le M
      _ = ((Fintype.card α : ℝ) ^ M) * (Real.exp (-(c / 2))) ^ M := mul_pow _ _ _
      _ = ((Fintype.card α : ℝ) ^ M) * Real.exp (-(c / 2) * (M : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hsum_lo : (Bad.card : ℝ) * Real.exp (-(c / 4) * (M : ℝ)) ≤
      ∑ ω : Fin M → α,
        (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) := by
    calc (Bad.card : ℝ) * Real.exp (-(c / 4) * (M : ℝ))
        = ∑ _ω ∈ Bad, Real.exp (-(c / 4) * (M : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle : (((Finset.univ.filter fun j : Fin M => ω j ∈ S).card : ℕ) : ℝ) ≤ (c / 4) * (M : ℝ) :=
            (Finset.mem_filter.mp hω).2
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by linarith only [hle])
      _ ≤ ∑ ω : Fin M → α, (Real.exp (-1)) ^ ((Finset.univ.filter fun j : Fin M => ω j ∈ S).card) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => pow_nonneg (Real.exp_pos _).le _
  have hcomb : (Bad.card : ℝ) * Real.exp (-(c / 4) * (M : ℝ)) ≤
      ((Fintype.card α : ℝ) ^ M) * Real.exp (-(c / 4) * (M : ℝ)) * Real.exp (-(c / 4) * (M : ℝ)) := by
    have heq : Real.exp (-(c / 2) * (M : ℝ)) =
        Real.exp (-(c / 4) * (M : ℝ)) * Real.exp (-(c / 4) * (M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq] at hsum_hi
    linarith only [hsum_lo, hsum_hi]
  have hcomb2 : (Bad.card : ℝ) * Real.exp (-(c / 4) * (M : ℝ)) ≤
      (((Fintype.card α : ℝ) ^ M) * Real.exp (-(c / 4) * (M : ℝ))) * Real.exp (-(c / 4) * (M : ℝ)) := by
    linarith only [hcomb]
  exact le_of_mul_le_mul_right hcomb2 (Real.exp_pos _)

private lemma sum_overlap_pairs_le (N M : ℕ) (hN : 0 < N) :
    ∑ ω : Fin M → (Fin 9 → Fin N),
      (((Finset.univ.filter fun p : Fin M × Fin M =>
          p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂).card : ℕ) : ℝ) ≤
      (81 / 2) * ((M : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) ^ 9) ^ M := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let PairSet : Finset (Fin M × Fin M) := Finset.univ.filter fun p => p.1 < p.2
  have hpt : ∀ ω : Fin M → (Fin 9 → Fin N),
      (((Finset.univ.filter fun p : Fin M × Fin M =>
          p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂).card : ℕ) : ℝ) ≤
      ∑ p ∈ PairSet, ∑ r₁ : Fin 9, ∑ r₂ : Fin 9, (if ω p.1 r₁ = ω p.2 r₂ then (1 : ℝ) else 0) := by
    intro ω
    have h1 : (Finset.univ.filter fun p : Fin M × Fin M =>
          p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂).card =
        ∑ p ∈ PairSet, if ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂ then 1 else 0 := by
      rw [Finset.sum_boole]
      congr 1; ext p; simp [PairSet]
    rw [h1, Nat.cast_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂
    · simp only [if_pos h, Nat.cast_one]
      rcases h with ⟨r₁, r₂, hr⟩
      have hge1 : (1 : ℝ) ≤ ∑ r₂' : Fin 9, (if ω p.1 r₁ = ω p.2 r₂' then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = (if ω p.1 r₁ = ω p.2 r₂ then (1 : ℝ) else 0) := by simp [hr]
          _ ≤ ∑ r₂' : Fin 9, (if ω p.1 r₁ = ω p.2 r₂' then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun r₂' : Fin 9 => if ω p.1 r₁ = ω p.2 r₂' then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₂)
      exact hge1.trans (Finset.single_le_sum
        (f := fun r₁' : Fin 9 => ∑ r₂' : Fin 9, if ω p.1 r₁' = ω p.2 r₂' then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₁))
    · simp only [if_neg h, Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsingle : ∀ (j₁ j₂ : Fin M), j₁ ≠ j₂ → ∀ (r₁ r₂ : Fin 9),
      (∑ ω : Fin M → (Fin 9 → Fin N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0)) * (N : ℝ) =
        ((N : ℝ) ^ 9) ^ M := by
    intro j₁ j₂ hne r₁ r₂
    letI : NeZero N := ⟨hN.ne'⟩
    have hshift : ∀ d : ZMod N,
        ∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0) =
        ∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ + d then (1 : ℝ) else 0) := by
      intro d
      let σ : (Fin M → (Fin 9 → ZMod N)) ≃ (Fin M → (Fin 9 → ZMod N)) :=
        { toFun := fun ω j r => if j = j₁ ∧ r = r₁ then ω j r - d else ω j r
          invFun := fun ω j r => if j = j₁ ∧ r = r₁ then ω j r + d else ω j r
          left_inv := fun ω => by ext j r; by_cases h : j = j₁ ∧ r = r₁ <;> simp [h]
          right_inv := fun ω => by ext j r; by_cases h : j = j₁ ∧ r = r₁ <;> simp [h] }
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h1 : σ ω j₁ r₁ = ω j₁ r₁ - d := by simp [σ]
      have h2 : σ ω j₂ r₂ = ω j₂ r₂ := by simp [σ, hne.symm]
      rw [h1, h2]
      have hiff : ω j₁ r₁ - d = ω j₂ r₂ ↔ ω j₁ r₁ = ω j₂ r₂ + d := sub_eq_iff_eq_add
      by_cases h : ω j₁ r₁ = ω j₂ r₂ + d
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    let eZ : Fin N ≃ ZMod N := Fintype.equivOfCardEq (by simp [ZMod.card])
    let eΩ : (Fin M → (Fin 9 → Fin N)) ≃ (Fin M → (Fin 9 → ZMod N)) :=
      Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => eZ
    have htr : ∑ ω : Fin M → (Fin 9 → Fin N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0) =
        ∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp eΩ]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [eΩ, eZ.injective.eq_iff]
    rw [htr]
    calc (∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0)) * (N : ℝ)
        = ∑ _d : ZMod N, ∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ then (1 : ℝ) else 0) := by
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul, mul_comm]
      _ = ∑ d : ZMod N, ∑ ω : Fin M → (Fin 9 → ZMod N), (if ω j₁ r₁ = ω j₂ r₂ + d then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun d _ => hshift d
      _ = ∑ ω : Fin M → (Fin 9 → ZMod N), ∑ d : ZMod N, (if ω j₁ r₁ = ω j₂ r₂ + d then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ _ω : Fin M → (Fin 9 → ZMod N), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (ω j₁ r₁ - ω j₂ r₂)]
          · simp
          · intro d _ hd
            have : ω j₁ r₁ ≠ ω j₂ r₂ + d := fun h => hd (eq_sub_of_add_eq' h.symm)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ((N : ℝ) ^ 9) ^ M := by
          simp [Finset.sum_const, Fintype.card_pi, ZMod.card]
  have hPair_card : (PairSet.card : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    have h2 : 2 * PairSet.card ≤ M * M := by
      have hdisj : Disjoint PairSet (Finset.univ.filter fun p : Fin M × Fin M => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hcard_swap : (Finset.univ.filter fun p : Fin M × Fin M => p.2 < p.1).card = PairSet.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
      have hle : PairSet.card + (Finset.univ.filter fun p : Fin M × Fin M => p.2 < p.1).card ≤ M * M := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
      omega
    have h2R : 2 * (PairSet.card : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast h2
    linarith only [h2R]
  calc ∑ ω : Fin M → (Fin 9 → Fin N),
        (((Finset.univ.filter fun p : Fin M × Fin M =>
            p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂).card : ℕ) : ℝ)
      ≤ ∑ ω : Fin M → (Fin 9 → Fin N),
          ∑ p ∈ PairSet, ∑ r₁ : Fin 9, ∑ r₂ : Fin 9, (if ω p.1 r₁ = ω p.2 r₂ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ p ∈ PairSet, ∑ r₁ : Fin 9, ∑ r₂ : Fin 9,
          ∑ ω : Fin M → (Fin 9 → Fin N), (if ω p.1 r₁ = ω p.2 r₂ then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    _ = ∑ _p ∈ PairSet, ∑ _r₁ : Fin 9, ∑ _r₂ : Fin 9, ((N : ℝ) ^ 9) ^ M / (N : ℝ) := by
        refine Finset.sum_congr rfl fun p hp =>
          Finset.sum_congr rfl fun r₁ _ =>
            Finset.sum_congr rfl fun r₂ _ => ?_
        rw [eq_div_iff hN_pos.ne']
        exact hsingle p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2) r₁ r₂
    _ = (PairSet.card : ℝ) * 81 * (((N : ℝ) ^ 9) ^ M / (N : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((M : ℝ) ^ 2 / 2) * 81 * (((N : ℝ) ^ 9) ^ M / (N : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hPair_card (by positivity : 0 ≤ (81 : ℝ) * (((N : ℝ) ^ 9) ^ M / (N : ℝ)))
        linarith only [h1]
    _ = (81 / 2) * ((M : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) ^ 9) ^ M := by ring

private lemma exists_absorbing_family (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    let c_abs : ℝ := ε ^ 4 / 8
    let β : ℝ := c_abs / 1000
    let κ : ℝ := 100 * β ^ 2
    ∃ N₁ : ℕ, ∀ (N : ℕ), N₁ ≤ N →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        (∀ v : Fin N, (2 / 3 - ε / 200) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ)) →
        (∀ Q : Finset (Fin N), (1 / 3 - (3 / 5) * ε) * (N : ℝ) ≤ (Q.card : ℝ) →
          ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ)) →
        ∃ (k : ℕ) (abs : Fin k → (Fin 9 → Fin N)),
          (k : ℝ) ≤ β * (N : ℝ) ∧
          (∀ j : Fin k, ValidAbs G (abs j)) ∧
          Pairwise (fun j₁ j₂ => Disjoint (Finset.univ.image (abs j₁)) (Finset.univ.image (abs j₂))) ∧
          (∀ x y z : Fin N,
            κ * (N : ℝ) ≤ ((Finset.univ.filter fun j : Fin k => Absorbs G x y z (abs j)).card : ℝ)) := by
  intro c_abs β κ
  have hc0 : 0 < c_abs := by dsimp only [c_abs]; positivity
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  let C_exp : ℝ := 96 / ((c_abs * β / 8) ^ 4)
  let N₁ : ℕ := max (⌈28 / ε⌉₊ + 1) (max (⌈4 / β⌉₊ + 1) (⌈C_exp⌉₊ + 1))
  refine ⟨N₁, fun N hN G _ hdeg hnonsparse => ?_⟩
  have hN_28 : 28 / ε ≤ (N : ℝ) := by
    have h1 : ⌈28 / ε⌉₊ ≤ N := (Nat.le_succ _).trans ((le_max_left _ _).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_4β : 4 / β ≤ (N : ℝ) := by
    have h1 : ⌈4 / β⌉₊ ≤ N := (Nat.le_succ _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hN_exp : C_exp < (N : ℝ) := by
    have h1 : ⌈C_exp⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have h2 : C_exp ≤ (⌈C_exp⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈C_exp⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_28
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_real_pos
  let M : ℕ := ⌊β * (N : ℝ)⌋₊
  have hM_le : (M : ℝ) ≤ β * (N : ℝ) := Nat.floor_le (by positivity)
  have hM_ge : (3 / 4) * β * (N : ℝ) ≤ (M : ℝ) := by
    have h1 : β * (N : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 4 ≤ β * (N : ℝ) := by
      have := (div_le_iff₀ hβ0).mp hN_4β; linarith only [this]
    linarith only [h1, h2]
  have hα_card : Fintype.card (Fin 9 → Fin N) = N ^ 9 := by simp
  have hα_pos : 0 < Fintype.card (Fin 9 → Fin N) := by rw [hα_card]; exact pow_pos hN_pos 9
  let Ω_card : ℝ := ((N : ℝ) ^ 9) ^ M
  have hΩ_pos : 0 < Ω_card := by dsimp only [Ω_card]; positivity
  -- Bad set 1: too many overlapping pairs
  let PairCount : (Fin M → (Fin 9 → Fin N)) → ℕ := fun ω =>
    (Finset.univ.filter fun p : Fin M × Fin M =>
      p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω p.1 r₁ = ω p.2 r₂).card
  let BadPair : Finset (Fin M → (Fin 9 → Fin N)) :=
    Finset.univ.filter fun ω => 82 * β ^ 2 * (N : ℝ) ≤ (PairCount ω : ℝ)
  have hBadPair_le : (BadPair.card : ℝ) ≤ (1 / 2) * Ω_card := by
    have hsum := sum_overlap_pairs_le N M hN_pos
    have hlo : (BadPair.card : ℝ) * (82 * β ^ 2 * (N : ℝ)) ≤
        ∑ ω : Fin M → (Fin 9 → Fin N), (PairCount ω : ℝ) := by
      calc (BadPair.card : ℝ) * (82 * β ^ 2 * (N : ℝ))
          = ∑ _ω ∈ BadPair, 82 * β ^ 2 * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ BadPair, (PairCount ω : ℝ) := Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Fin M → (Fin 9 → Fin N), (PairCount ω : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hM2 : (M : ℝ) ^ 2 / (N : ℝ) ≤ β ^ 2 * (N : ℝ) := by
      rw [div_le_iff₀ hN_real_pos]
      have hsq : (M : ℝ) ^ 2 ≤ (β * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
      linarith only [hsq]
    have hhi : (81 / 2) * ((M : ℝ) ^ 2 / (N : ℝ)) * Ω_card ≤
        ((1 / 2) * Ω_card) * (82 * β ^ 2 * (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hM2 hΩ_pos.le
      have h2 : (0 : ℝ) ≤ β ^ 2 * (N : ℝ) * Ω_card := by positivity
      linarith only [h1, h2]
    have hpos_fac : 0 < 82 * β ^ 2 * (N : ℝ) := by positivity
    exact le_of_mul_le_mul_right (hlo.trans (hsum.trans hhi)) hpos_fac
  -- Bad set 2: some triple (x,y,z) has ≤ (c_abs / 4) * M absorbers
  let BadTri (p : Fin N × Fin N × Fin N) : Finset (Fin M → (Fin 9 → Fin N)) :=
    Finset.univ.filter fun ω =>
      (((Finset.univ.filter fun j : Fin M => Absorbs G p.1 p.2.1 p.2.2 (ω j)).card : ℕ) : ℝ) ≤
        (c_abs / 4) * (M : ℝ)
  have hBadTri_each : ∀ p : Fin N × Fin N × Fin N,
      ((BadTri p).card : ℝ) ≤ Ω_card * Real.exp (-(c_abs / 4) * (M : ℝ)) := by
    intro ⟨x, y, z⟩
    let S : Finset (Fin 9 → Fin N) := Finset.univ.filter fun a => Absorbs G x y z a
    have hSc : c_abs * (Fintype.card (Fin 9 → Fin N) : ℝ) ≤ (S.card : ℝ) := by
      rw [hα_card, Nat.cast_pow]
      exact count_absorbers_ge G hε0 hε1 hN_28 hdeg hnonsparse x y z
    have hch := chernoff_lower_tail hα_pos M S hc0 hSc
    have hcard_eq : (Fintype.card (Fin 9 → Fin N) : ℝ) ^ M = Ω_card := by
      rw [hα_card, Nat.cast_pow]
    rw [hcard_eq] at hch
    have hEq : BadTri (x, y, z) = Finset.univ.filter fun ω : Fin M → (Fin 9 → Fin N) =>
        (((Finset.univ.filter fun j : Fin M => ω j ∈ S).card : ℕ) : ℝ) ≤ (c_abs / 4) * (M : ℝ) := by
      ext ω; simp [BadTri, S]
    rw [hEq]
    exact hch
  have hBadTri_union : (((Finset.univ : Finset (Fin N × Fin N × Fin N)).biUnion BadTri).card : ℝ) <
      (1 / 4) * Ω_card := by
    have h1 : (((Finset.univ : Finset (Fin N × Fin N × Fin N)).biUnion BadTri).card : ℝ) ≤
        ∑ p : Fin N × Fin N × Fin N, ((BadTri p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ p : Fin N × Fin N × Fin N, ((BadTri p).card : ℝ) ≤
        (N : ℝ) ^ 3 * (Ω_card * Real.exp (-(c_abs / 4) * (M : ℝ))) := by
      calc ∑ p : Fin N × Fin N × Fin N, ((BadTri p).card : ℝ)
          ≤ ∑ _p : Fin N × Fin N × Fin N, Ω_card * Real.exp (-(c_abs / 4) * (M : ℝ)) :=
            Finset.sum_le_sum fun p _ => hBadTri_each p
        _ = (N : ℝ) ^ 3 * (Ω_card * Real.exp (-(c_abs / 4) * (M : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    -- Bound exp(-(c_abs / 4) * M) using u^4 / 24 ≤ exp u
    let u : ℝ := (c_abs / 4) * (M : ℝ)
    have hu_ge : (c_abs * β / 8) * (N : ℝ) ≤ u := by
      dsimp only [u]
      have h1 := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ c_abs / 4)
      have h2 : (c_abs * β / 8) * (N : ℝ) ≤ (c_abs / 4) * ((3 / 4) * β * (N : ℝ)) := by
        have : 0 ≤ c_abs * β * (N : ℝ) := by positivity
        linarith only [this]
      linarith only [h1, h2]
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
    have hu4_le : u ^ 4 / 24 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have h4 : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ i ∈ Finset.range 5, u ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac] at h4
      exact h4.trans hsum
    have hexp_inv : Real.exp (-u) ≤ 24 / u ^ 4 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hu_pos 4), mul_comm, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos u)]
      linarith only [hu4_le]
    have hu4_lo : ((c_abs * β / 8) ^ 4) * (N : ℝ) ^ 4 ≤ u ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hu_ge 4
      rw [mul_pow] at this
      exact this
    have hN3_exp : (N : ℝ) ^ 3 * Real.exp (-u) < 1 / 4 := by
      have hinv2 : 24 / u ^ 4 ≤ 24 / (((c_abs * β / 8) ^ 4) * (N : ℝ) ^ 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hu4_lo
      have hstep : (N : ℝ) ^ 3 * Real.exp (-u) ≤ 24 / (((c_abs * β / 8) ^ 4) * (N : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left (hexp_inv.trans hinv2) (by positivity : 0 ≤ (N : ℝ) ^ 3)
        have heq : (N : ℝ) ^ 3 * (24 / (((c_abs * β / 8) ^ 4) * (N : ℝ) ^ 4)) =
            24 / (((c_abs * β / 8) ^ 4) * (N : ℝ)) := by field_simp [hN_real_pos.ne']
        linarith only [ha, heq]
      have hstrict : 24 / (((c_abs * β / 8) ^ 4) * (N : ℝ)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 96 < (N : ℝ) * (c_abs * β / 8) ^ 4 := (div_lt_iff₀ (by positivity)).mp hN_exp
        linarith only [h1]
      exact lt_of_le_of_lt hstep hstrict
    have h3 : (N : ℝ) ^ 3 * (Ω_card * Real.exp (-u)) < (1 / 4) * Ω_card := by
      have := mul_lt_mul_of_pos_right hN3_exp hΩ_pos
      linarith only [this]
    have h4 : (N : ℝ) ^ 3 * (Ω_card * Real.exp (-(c_abs / 4) * (M : ℝ))) =
        (N : ℝ) ^ 3 * (Ω_card * Real.exp (-u)) := by dsimp only [u]; ring_nf
    rw [h4] at h2
    exact lt_of_le_of_lt (h1.trans h2) h3
  -- Exists good ω₀ outside BadPair ∪ ⋃ BadTri
  have hgood_ne : (Finset.univ \ (BadPair ∪ (Finset.univ : Finset (Fin N × Fin N × Fin N)).biUnion BadTri)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin M → (Fin 9 → Fin N))) ⊆
        BadPair ∪ (Finset.univ : Finset (Fin N × Fin N × Fin N)).biUnion BadTri :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard_univ : ((Finset.univ : Finset (Fin M → (Fin 9 → Fin N))).card : ℝ) = Ω_card := by
      simp [Ω_card, Fintype.card_pi, Fintype.card_fin]
    have hle : Ω_card ≤ (BadPair.card : ℝ) +
        (((Finset.univ : Finset (Fin N × Fin N × Fin N)).biUnion BadTri).card : ℝ) := by
      rw [← hcard_univ]
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith only [hle, hBadPair_le, hBadTri_union, hΩ_pos]
  obtain ⟨ω₀, hω₀⟩ := hgood_ne
  rw [Finset.mem_sdiff, Finset.mem_union] at hω₀
  have hω₀_pair : (PairCount ω₀ : ℝ) < 82 * β ^ 2 * (N : ℝ) := by
    have hnot : ω₀ ∉ BadPair := fun h => hω₀.2 (Or.inl h)
    simpa only [BadPair, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
  have hω₀_tri : ∀ x y z : Fin N,
      (c_abs / 4) * (M : ℝ) <
        (((Finset.univ.filter fun j : Fin M => Absorbs G x y z (ω₀ j)).card : ℕ) : ℝ) := by
    intro x y z
    have hnot : ω₀ ∉ BadTri (x, y, z) :=
      fun h => hω₀.2 (Or.inr (Finset.mem_biUnion.mpr ⟨(x, y, z), Finset.mem_univ _, h⟩))
    simpa only [BadTri, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hnot
  -- Prune overlapping and non-valid tuples
  let Keep : Finset (Fin M) := Finset.univ.filter fun j : Fin M =>
    ValidAbs G (ω₀ j) ∧ ∀ j' : Fin M, j < j' →
      Disjoint (Finset.univ.image (ω₀ j)) (Finset.univ.image (ω₀ j'))
  let eK : Fin Keep.card ≃ Keep := (Finset.equivFin Keep).symm
  refine ⟨Keep.card, fun i => ω₀ (eK i).1, ?_, ?_, ?_, ?_⟩
  · have hle : (Keep.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Keep).trans (by simp)
    exact hle.trans hM_le
  · intro i
    exact (Finset.mem_filter.mp (eK i).2).2.1
  · intro i₁ i₂ hne
    have hne' : (eK i₁).1 ≠ (eK i₂).1 := fun h => hne (eK.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact (Finset.mem_filter.mp (eK i₁).2).2.2 _ hlt
    · exact ((Finset.mem_filter.mp (eK i₂).2).2.2 _ hgt).symm
  · intro x y z
    have hcard_eq : (Finset.univ.filter fun i : Fin Keep.card => Absorbs G x y z (ω₀ (eK i).1)).card =
        (Keep.filter fun j => Absorbs G x y z (ω₀ j)).card := by
      refine Finset.card_bij (fun i _ => (eK i).1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(eK i).2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact eK.injective (Subtype.ext h)
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        exact ⟨eK.symm ⟨j, hj'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj'.2⟩, by simp⟩
    rw [hcard_eq]
    -- Every j with Absorbs x y z (ω₀ j) that is NOT in Keep has some j' > j overlapping it
    let Hit : Finset (Fin M) := Finset.univ.filter fun j => Absorbs G x y z (ω₀ j)
    let Dropped : Finset (Fin M) := Hit \ Keep
    have hDrop_le : Dropped.card ≤ PairCount ω₀ := by
      have hex : ∀ j ∈ Dropped, ∃ j' : Fin M, j < j' ∧ ∃ r₁ r₂ : Fin 9, ω₀ j r₁ = ω₀ j' r₂ := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        have hAbs : Absorbs G x y z (ω₀ j) := (Finset.mem_filter.mp hj.1).2
        have hnotK : j ∉ Keep := hj.2
        simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and, hAbs.1, true_and] at hnotK
        push Not at hnotK
        rcases hnotK with ⟨j', hlt, hndisj⟩
        rw [Finset.not_disjoint_iff] at hndisj
        rcases hndisj with ⟨v, hv1, hv2⟩
        rcases Finset.mem_image.mp hv1 with ⟨r₁, -, hr₁⟩
        rcases Finset.mem_image.mp hv2 with ⟨r₂, -, hr₂⟩
        exact ⟨j', hlt, r₁, r₂, hr₁.trans hr₂.symm⟩
      let witness : Fin M → Fin M := fun j =>
        if h : j ∈ Dropped then (hex j h).choose else j
      have hinj : Set.InjOn (fun j => (j, witness j)) (Dropped : Set (Fin M)) :=
        fun j₁ _ j₂ _ h => congrArg Prod.fst h
      have hsub : Dropped.image (fun j => (j, witness j)) ⊆
          Finset.univ.filter fun p : Fin M × Fin M =>
            p.1 < p.2 ∧ ∃ r₁ r₂ : Fin 9, ω₀ p.1 r₁ = ω₀ p.2 r₂ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hspec := (hex j hj).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [witness, dif_pos hj]
        exact hspec
      calc Dropped.card = (Dropped.image fun j => (j, witness j)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ PairCount ω₀ := Finset.card_le_card hsub
    have hsplit : Hit.card ≤ (Keep.filter fun j => Absorbs G x y z (ω₀ j)).card + Dropped.card := by
      have hsub : Hit ⊆ (Keep.filter fun j => Absorbs G x y z (ω₀ j)) ∪ Dropped := by
        intro j hj
        by_cases hjK : j ∈ Keep
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjK, (Finset.mem_filter.mp hj).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hjK⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsplitR : (Hit.card : ℝ) ≤
        ((Keep.filter fun j => Absorbs G x y z (ω₀ j)).card : ℝ) + (Dropped.card : ℝ) := by
      exact_mod_cast hsplit
    have hDropR : (Dropped.card : ℝ) ≤ (PairCount ω₀ : ℝ) := Nat.cast_le.mpr hDrop_le
    have hHit_lo : (3 / 16) * c_abs * β * (N : ℝ) < (Hit.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ c_abs / 4)
      have h2 := hω₀_tri x y z
      linarith only [h1, h2]
    have hdiff : κ * (N : ℝ) + 82 * β ^ 2 * (N : ℝ) ≤ (3 / 16) * c_abs * β * (N : ℝ) := by
      have h1 : κ + 82 * β ^ 2 ≤ (3 / 16) * c_abs * β := by
        dsimp only [κ, β]
        have hsq : 0 ≤ c_abs ^ 2 := sq_nonneg c_abs
        linarith only [hsq]
      have := mul_le_mul_of_nonneg_right h1 hN_real_pos.le
      linarith only [this]
    linarith only [hsplitR, hDropR, hω₀_pair, hHit_lo, hdiff]

private def absSlot : Fin 3 × Fin 3 → Fin 9
  | (0, 0) => 0 | (0, 1) => 3 | (0, 2) => 4
  | (1, 0) => 1 | (1, 1) => 5 | (1, 2) => 6
  | (2, 0) => 2 | (2, 1) => 7 | (2, 2) => 8

private lemma absSlot_injective : Function.Injective absSlot := by decide

private def usedSlot : Fin 4 × Fin 3 → Fin 3 ⊕ Fin 9
  | (0, 0) => Sum.inr 0 | (0, 1) => Sum.inr 1 | (0, 2) => Sum.inr 2
  | (1, 0) => Sum.inl 0 | (1, 1) => Sum.inr 3 | (1, 2) => Sum.inr 4
  | (2, 0) => Sum.inl 1 | (2, 1) => Sum.inr 5 | (2, 2) => Sum.inr 6
  | (3, 0) => Sum.inl 2 | (3, 1) => Sum.inr 7 | (3, 2) => Sum.inr 8

private lemma usedSlot_injective : Function.Injective usedSlot := by decide

private lemma exact_triangle_factor (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 3 ∣ N →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
        (∀ v : Fin N, (2 / 3 - ε / 200) * (N : ℝ) ≤ ((G.neighborFinset v).card : ℝ)) →
        (∀ Q : Finset (Fin N), (1 / 3 - (3 / 5) * ε) * (N : ℝ) ≤ (Q.card : ℝ) →
          ε * (N : ℝ) ^ 2 < ((G.interedges Q Q).card : ℝ)) →
        ∃ tr : Fin (N / 3) × Fin 3 ↪ Fin N,
          ∀ i a b, a ≠ b → G.Adj (tr (i, a)) (tr (i, b)) := by
  let c_abs : ℝ := ε ^ 4 / 8
  let β : ℝ := c_abs / 1000
  let κ : ℝ := 100 * β ^ 2
  have hc0 : 0 < c_abs := by dsimp only [c_abs]; positivity
  have hc_le : c_abs ≤ ε / 8 := by
    dsimp only [c_abs]
    have h1 : ε ^ 3 ≤ 1 := by
      have : ε ≤ 1 := by linarith only [hε1]
      exact pow_le_one₀ hε0.le this
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith only [h2]
  have hβ0 : 0 < β := by dsimp only [β]; positivity
  have h9β : 9 * β ≤ ε / 500 := by dsimp only [β]; linarith only [hc_le, hε0]
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  have hκ1 : κ ≤ 1 / 4 := by
    have hβ_le : β ≤ 1 / 1000 := by linarith only [h9β, hε1]
    dsimp only [κ]
    nlinarith only [hβ0, hβ_le]
  obtain ⟨N₁, hAbsFam⟩ := exists_absorbing_family ε hε0 hε1
  obtain ⟨N₂, hTile⟩ := almost_triangle_tiling ε κ hε0 hε1 hκ0 hκ1
  let N₀ : ℕ := max N₁ (2 * N₂ + 1)
  refine ⟨N₀, fun N hN h3N G _ hdeg hnonsparse => ?_⟩
  have hN_N1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_N2 : 2 * N₂ + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact Nat.cast_pos.mpr this
  obtain ⟨k, abs, hk_le, hValid, hAbs_disj, hAbs_many⟩ := hAbsFam N hN_N1 G hdeg hnonsparse
  let A : Finset (Fin N) := (Finset.univ : Finset (Fin k)).biUnion fun j => Finset.univ.image (abs j)
  have hA_card : A.card = 9 * k := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hAbs_disj hij)]
    have h9 : ∀ j : Fin k, (Finset.univ.image (abs j)).card = 9 := fun j => by
      rw [Finset.card_image_of_injective _ (hValid j).1]; simp
    simp [h9, mul_comm]
  let V' : Finset (Fin N) := Finset.univ \ A
  let N' : ℕ := V'.card
  have hN'_eq : N' + A.card = N := by
    simpa only [V', Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have hA_le : (A.card : ℝ) ≤ (ε / 500) * (N : ℝ) := by
    rw [hA_card]; push_cast
    have hk_le' : (k : ℝ) ≤ β * (N : ℝ) := hk_le
    have h1 := mul_le_mul_of_nonneg_left hk_le' (by norm_num : (0 : ℝ) ≤ 9)
    have h2 := mul_le_mul_of_nonneg_right h9β hN_real_pos.le
    have h3 : 9 * (β * (N : ℝ)) = 9 * β * (N : ℝ) := by ring
    linarith only [h1, h2, h3]
  have hN'_lo : (1 - ε / 500) * (N : ℝ) ≤ (N' : ℝ) := by
    have hsum : (N' : ℝ) + (A.card : ℝ) = (N : ℝ) := by exact_mod_cast hN'_eq
    linarith only [hsum, hA_le]
  have hN'_ge_N2 : N₂ ≤ N' := by
    have hhalf : (N : ℝ) / 2 ≤ (N' : ℝ) := by
      have : ε / 500 ≤ 1 / 2 := by linarith only [hε1]
      have h1 := mul_le_mul_of_nonneg_right this hN_real_pos.le
      linarith only [hN'_lo, h1]
    have h1 : 2 * N₂ ≤ N := by omega
    have h1R : 2 * (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    have h2R : (N₂ : ℝ) ≤ (N' : ℝ) := by linarith only [hhalf, h1R]
    exact_mod_cast h2R
  let e' : Fin N' ≃ V' := (Finset.equivFin V').symm
  let G' : SimpleGraph (Fin N') :=
    { Adj := fun u v => G.Adj (e' u).1 (e' v).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG'_deg : ∀ v : Fin N', (2 / 3 - ε / 100) * (N' : ℝ) ≤ ((G'.neighborFinset v).card : ℝ) := by
    intro v
    have hv_deg := hdeg (e' v).1
    have hdrop : (G.neighborFinset (e' v).1).card ≤ (G'.neighborFinset v).card + A.card := by
      have hsub : G.neighborFinset (e' v).1 ⊆
          ((G'.neighborFinset v).image fun w => (e' w).1) ∪ A := by
        intro w hw
        by_cases hwA : w ∈ A
        · exact Finset.mem_union_right _ hwA
        · have hwV' : w ∈ V' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwA⟩
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e'.symm ⟨w, hwV'⟩, ?_, by simp⟩)
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          simpa [G'] using hw
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le _))
    have hdropR : ((G.neighborFinset (e' v).1).card : ℝ) ≤ ((G'.neighborFinset v).card : ℝ) + (A.card : ℝ) := by
      exact_mod_cast hdrop
    have hN'_le_N : (N' : ℝ) ≤ (N : ℝ) := by
      have : N' ≤ N := by omega
      exact_mod_cast this
    have h1 : (2 / 3 - ε / 100) * (N' : ℝ) ≤ (2 / 3 - ε / 100) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN'_le_N (by linarith only [hε1])
    have h2 : 0 ≤ ε * (N : ℝ) := by positivity
    linarith only [hv_deg, hdropR, hA_le, h1, h2]
  have hG'_nonsparse : ∀ Q' : Finset (Fin N'), (1 / 3 - ε / 2) * (N' : ℝ) ≤ (Q'.card : ℝ) →
      ε * (N' : ℝ) ^ 2 < ((G'.interedges Q' Q').card : ℝ) := by
    intro Q' hQ'
    let Q : Finset (Fin N) := Q'.image fun u => (e' u).1
    have hQ_card : Q.card = Q'.card :=
      Finset.card_image_of_injective _ fun u v h => e'.injective (Subtype.ext h)
    have hQ_ge : (1 / 3 - (3 / 5) * ε) * (N : ℝ) ≤ (Q.card : ℝ) := by
      rw [hQ_card]
      have h1 : (1 / 3 - ε / 2) * ((1 - ε / 500) * (N : ℝ)) ≤ (1 / 3 - ε / 2) * (N' : ℝ) :=
        mul_le_mul_of_nonneg_left hN'_lo (by linarith only [hε1])
      have h2 : (1 / 3 - (3 / 5) * ε) ≤ (1 / 3 - ε / 2) * (1 - ε / 500) := by
        nlinarith only [hε0, hε1]
      have h3 := mul_le_mul_of_nonneg_right h2 hN_real_pos.le
      linarith only [hQ', h1, h3]
    have hQe := hnonsparse Q hQ_ge
    have hcard_eq : (G'.interedges Q' Q').card = (G.interedges Q Q).card := by
      refine Finset.card_bij (fun p _ => ((e' p.1).1, (e' p.2).1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rw [SimpleGraph.mk_mem_interedges_iff] at hp ⊢
        exact ⟨Finset.mem_image_of_mem _ hp.1, Finset.mem_image_of_mem _ hp.2.1, hp.2.2⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        exact Prod.ext (e'.injective (Subtype.ext (congrArg Prod.fst h)))
          (e'.injective (Subtype.ext (congrArg Prod.snd h)))
      · intro ⟨x, y⟩ hp
        rw [SimpleGraph.mk_mem_interedges_iff] at hp
        rcases Finset.mem_image.mp hp.1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hp.2.1 with ⟨v, hv, rfl⟩
        exact ⟨(u, v), G'.mk_mem_interedges_iff.mpr ⟨hu, hv, hp.2.2⟩, rfl⟩
    rw [hcard_eq]
    have hN'_le_N : (N' : ℝ) ≤ (N : ℝ) := by
      have : N' ≤ N := by omega
      exact_mod_cast this
    have hsq : ε * (N' : ℝ) ^ 2 ≤ ε * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN'_le_N 2) hε0.le
    linarith only [hQe, hsq]
  obtain ⟨m, tr', htr'_adj, htr'_rem⟩ := hTile N' hN'_ge_N2 G' hG'_deg hG'_nonsparse
  -- Uncovered vertices R ⊆ V'
  let Cov' : Finset (Fin N) := (Finset.univ : Finset (Fin m × Fin 3)).image fun p => (e' (tr' p)).1
  let R : Finset (Fin N) := V' \ Cov'
  have hCov'_sub : Cov' ⊆ V' := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact (e' (tr' p)).2
  have hCov'_card : Cov'.card = 3 * m := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => tr'.injective (e'.injective (Subtype.ext h)))]
    simp [mul_comm]
  have hR_card : R.card + 3 * m = N' := by
    rw [← hCov'_card]
    exact Finset.card_sdiff_add_card_eq_card hCov'_sub
  have h3R : 3 ∣ R.card := by omega
  let s : ℕ := R.card / 3
  have hs3 : 3 * s = R.card := Nat.mul_div_cancel' h3R
  have hs_lt : (s : ℝ) ≤ κ * (N : ℝ) := by
    have hN'_le_N : (N' : ℝ) ≤ (N : ℝ) := by
      have : N' ≤ N := by omega
      exact_mod_cast this
    have hR_le : (R.card : ℝ) ≤ κ * (N' : ℝ) := by
      have h1 : (R.card : ℝ) + 3 * (m : ℝ) = (N' : ℝ) := by exact_mod_cast hR_card
      linarith only [h1, htr'_rem]
    have h1 : (R.card : ℝ) ≤ κ * (N : ℝ) := hR_le.trans (mul_le_mul_of_nonneg_left hN'_le_N hκ0.le)
    have hs_le_R : (s : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast (show s ≤ R.card by omega)
    exact hs_le_R.trans h1
  -- Partition R into s triples via Fin s × Fin 3 ≃ R
  let eR3 : Fin s × Fin 3 ≃ R :=
    (finProdFinEquiv.trans (Equiv.cast (by rw [mul_comm, hs3]))).trans (Finset.equivFin R).symm
  -- Greedily assign distinct absorbers φ : Fin s ↪ Fin k to the s triples
  have hgreedy : ∀ (r : ℕ) (hr : r ≤ s),
      ∃ φ : Fin r ↪ Fin k, ∀ t : Fin r,
        let t' : Fin s := ⟨t.1, lt_of_lt_of_le t.2 hr⟩
        Absorbs G (eR3 (t', 0)).1 (eR3 (t', 1)).1 (eR3 (t', 2)).1 (abs (φ t)) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun t => Fin.elim0 t⟩
    | succ r ih =>
      intro hr
      obtain ⟨φ', hφ'⟩ := ih (Nat.le_of_succ_le hr)
      let t_last : Fin s := ⟨r, hr⟩
      let Cand : Finset (Fin k) := Finset.univ.filter fun j =>
        Absorbs G (eR3 (t_last, 0)).1 (eR3 (t_last, 1)).1 (eR3 (t_last, 2)).1 (abs j)
      have hCand_gt : (Finset.univ.image φ').card < Cand.card := by
        have himg : (Finset.univ.image φ').card = r := by
          rw [Finset.card_image_of_injective _ φ'.injective]; simp
        rw [himg]
        have hCand_ge := hAbs_many (eR3 (t_last, 0)).1 (eR3 (t_last, 1)).1 (eR3 (t_last, 2)).1
        have hr_lt_s : (r : ℝ) < (s : ℝ) := by exact_mod_cast (show r < s by omega)
        have hlt : (r : ℝ) < (Cand.card : ℝ) := lt_of_lt_of_le hr_lt_s (hs_lt.trans hCand_ge)
        exact Nat.cast_lt.mp hlt
      have hdiff_ne : (Cand \ Finset.univ.image φ').Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
        not_lt_of_ge (Finset.card_le_card hsub) hCand_gt
      obtain ⟨j_new, hj_new⟩ := hdiff_ne
      rw [Finset.mem_sdiff] at hj_new
      let φFun : Fin (r + 1) → Fin k := Fin.snoc φ' j_new
      have hφ_inj : Function.Injective φFun := by
        intro a b hab
        by_cases ha : a = Fin.last r
        · subst ha
          by_cases hb : b = Fin.last r
          · exact hb.symm
          · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
            simp only [φFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact (hj_new.2 (hab ▸ Finset.mem_image_of_mem φ' (Finset.mem_univ b'))).elim
        · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
          by_cases hb : b = Fin.last r
          · subst hb
            simp only [φFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact (hj_new.2 (hab.symm ▸ Finset.mem_image_of_mem φ' (Finset.mem_univ a'))).elim
          · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
            simp only [φFun, Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (φ'.injective hab)
      refine ⟨⟨φFun, hφ_inj⟩, fun t => ?_⟩
      by_cases ht : t = Fin.last r
      · subst ht; simpa [φFun, t_last] using (Finset.mem_filter.mp hj_new.1).2
      · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.mpr ht
        simpa [φFun] using hφ' t'
  obtain ⟨φ, hφ⟩ := hgreedy s le_rfl
  -- Now assemble all triangles: m + 4 * s + 3 * (k - s) = N / 3
  let Unused : Finset (Fin k) := Finset.univ \ Finset.univ.image φ
  have hUnused_card : Unused.card + s = k := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image φ))
    rw [Finset.card_image_of_injective _ φ.injective] at h1
    simpa only [Unused, Finset.card_univ, Fintype.card_fin] using h1
  let eU : Fin Unused.card ≃ Unused := (Finset.equivFin Unused).symm
  let total : ℕ := m + 4 * s + 3 * Unused.card
  have htotal_eq : total = N / 3 := by
    have h1 : 3 * total = N := by dsimp only [total]; omega
    omega
  let partIdx : Fin (N / 3) ≃ Fin m ⊕ (Fin s × Fin 4) ⊕ (Fin Unused.card × Fin 3) :=
    (finCongr htotal_eq.symm).trans
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))))
        (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)))).trans
        (Equiv.sumAssoc _ _ _))
  let usedTri (t : Fin s) (c : Fin 4) (r : Fin 3) : Fin N :=
    match usedSlot (c, r) with
    | Sum.inl d => (eR3 (t, d)).1
    | Sum.inr s9 => abs (φ t) s9
  let rawMap : (Fin m ⊕ (Fin s × Fin 4) ⊕ (Fin Unused.card × Fin 3)) × Fin 3 → Fin N :=
    fun ⟨idx, r⟩ =>
      match idx with
      | Sum.inl i => (e' (tr' (i, r))).1
      | Sum.inr (Sum.inl (t, c)) => usedTri t c r
      | Sum.inr (Sum.inr (u, c)) => abs (eU u).1 (absSlot (c, r))
  have hraw_inj : Function.Injective rawMap := by
    have habs_in_A : ∀ (j : Fin k) (r : Fin 9), abs j r ∈ A := fun j r =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    have hV'_notA : ∀ (x : V'), x.1 ∉ A := fun x => (Finset.mem_sdiff.mp x.2).2
    have hR_notA : ∀ (p : Fin s × Fin 3), (eR3 p).1 ∉ A := fun p =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (eR3 p).2).1).2
    have hR_notCov : ∀ (p : Fin s × Fin 3), (eR3 p).1 ∉ Cov' := fun p =>
      (Finset.mem_sdiff.mp (eR3 p).2).2
    have hCov_mem : ∀ (i : Fin m) (r : Fin 3), (e' (tr' (i, r))).1 ∈ Cov' := fun i r =>
      Finset.mem_image_of_mem _ (Finset.mem_univ (i, r))
    have h_abs_eq : ∀ {j₁ j₂ : Fin k} {r₁ r₂ : Fin 9}, abs j₁ r₁ = abs j₂ r₂ → j₁ = j₂ ∧ r₁ = r₂ := by
      intro j₁ j₂ r₁ r₂ heq
      by_cases hj : j₁ = j₂
      · subst hj; exact ⟨rfl, (hValid j₁).1 heq⟩
      · exact (Finset.disjoint_left.mp (hAbs_disj hj)
          (Finset.mem_image_of_mem _ (Finset.mem_univ r₁))
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r₂))).elim
    have hU_ne_φ : ∀ (u : Fin Unused.card) (t : Fin s), (eU u).1 ≠ φ t := fun u t h =>
      (Finset.mem_sdiff.mp (eU u).2).2 (h ▸ Finset.mem_image_of_mem φ (Finset.mem_univ t))
    rintro ⟨idx₁, r₁⟩ ⟨idx₂, r₂⟩ heq
    rcases idx₁ with i₁ | ⟨t₁, c₁⟩ | ⟨u₁, c₁⟩ <;> rcases idx₂ with i₂ | ⟨t₂, c₂⟩ | ⟨u₂, c₂⟩
    · simp only [rawMap] at heq
      have hp := tr'.injective (e'.injective (Subtype.ext heq))
      have hi : i₁ = i₂ := congrArg Prod.fst hp
      have hr : r₁ = r₂ := congrArg Prod.snd hp
      subst hi; subst hr; rfl
    · exfalso; simp only [rawMap, usedTri] at heq
      cases h2 : usedSlot (c₂, r₂) with
      | inl d => simp only [h2] at heq; exact hR_notCov (t₂, d) (by rw [← heq]; exact hCov_mem i₁ r₁)
      | inr s9 => simp only [h2] at heq; exact hV'_notA (e' (tr' (i₁, r₁))) (by rw [heq]; exact habs_in_A _ s9)
    · exfalso; simp only [rawMap] at heq
      exact hV'_notA (e' (tr' (i₁, r₁))) (by rw [heq]; exact habs_in_A _ _)
    · exfalso; simp only [rawMap, usedTri] at heq
      cases h1 : usedSlot (c₁, r₁) with
      | inl d => simp only [h1] at heq; exact hR_notCov (t₁, d) (by rw [heq]; exact hCov_mem i₂ r₂)
      | inr s9 => simp only [h1] at heq; exact hV'_notA (e' (tr' (i₂, r₂))) (by rw [← heq]; exact habs_in_A _ s9)
    · simp only [rawMap, usedTri] at heq
      cases h1 : usedSlot (c₁, r₁) with
      | inl d₁ =>
        cases h2 : usedSlot (c₂, r₂) with
        | inl d₂ =>
          simp only [h1, h2] at heq
          have hp := eR3.injective (Subtype.ext heq)
          have ht : t₁ = t₂ := congrArg Prod.fst hp
          have hd : d₁ = d₂ := congrArg Prod.snd hp
          have hcr := usedSlot_injective (h1.trans (congrArg Sum.inl hd |>.trans h2.symm))
          subst ht; rcases hcr with ⟨rfl, rfl⟩; rfl
        | inr s9 => simp only [h1, h2] at heq; exact (hR_notA (t₁, d₁) (by rw [heq]; exact habs_in_A _ s9)).elim
      | inr s9₁ =>
        cases h2 : usedSlot (c₂, r₂) with
        | inl d₂ => simp only [h1, h2] at heq; exact (hR_notA (t₂, d₂) (by rw [← heq]; exact habs_in_A _ s9₁)).elim
        | inr s9₂ =>
          simp only [h1, h2] at heq
          obtain ⟨hφeq, hs9⟩ := h_abs_eq heq
          have ht := φ.injective hφeq
          have hcr := usedSlot_injective (h1.trans (congrArg Sum.inr hs9 |>.trans h2.symm))
          subst ht; rcases hcr with ⟨rfl, rfl⟩; rfl
    · exfalso; simp only [rawMap, usedTri] at heq
      cases h1 : usedSlot (c₁, r₁) with
      | inl d => simp only [h1] at heq; exact hR_notA (t₁, d) (by rw [heq]; exact habs_in_A _ _)
      | inr s9 => simp only [h1] at heq; exact hU_ne_φ u₂ t₁ (h_abs_eq heq).1.symm
    · exfalso; simp only [rawMap] at heq
      exact hV'_notA (e' (tr' (i₂, r₂))) (by rw [← heq]; exact habs_in_A _ _)
    · exfalso; simp only [rawMap, usedTri] at heq
      cases h2 : usedSlot (c₂, r₂) with
      | inl d => simp only [h2] at heq; exact hR_notA (t₂, d) (by rw [← heq]; exact habs_in_A _ _)
      | inr s9 => simp only [h2] at heq; exact hU_ne_φ u₁ t₂ (h_abs_eq heq).1
    · simp only [rawMap] at heq
      obtain ⟨hu, hs⟩ := h_abs_eq heq
      have hu' := eU.injective (Subtype.ext hu)
      have hcr := absSlot_injective hs
      subst hu'; rcases hcr with ⟨rfl, rfl⟩; rfl
  let tr : Fin (N / 3) × Fin 3 ↪ Fin N :=
    (Equiv.prodCongr partIdx (Equiv.refl (Fin 3))).toEmbedding.trans ⟨rawMap, hraw_inj⟩
  refine ⟨tr, fun i a b hab => ?_⟩
  change G.Adj (rawMap (partIdx i, a)) (rawMap (partIdx i, b))
  rcases hidx : partIdx i with idx | ⟨t, c⟩ | ⟨u, c⟩
  · exact htr'_adj idx a b hab
  · have hA := hφ t
    have hV := hA.1
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp only [rawMap, usedTri, usedSlot] at hab ⊢ <;>
      first | exact (hab rfl).elim | exact hV.2.1 | exact hV.2.1.symm |
        exact hV.2.2.1 | exact hV.2.2.1.symm | exact hV.2.2.2.1 | exact hV.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.2.2.2 | exact hV.2.2.2.2.2.2.2.2.2.2.2.2.symm |
        exact hA.2.1 | exact hA.2.1.symm | exact hA.2.2.1 | exact hA.2.2.1.symm |
        exact hA.2.2.2.1 | exact hA.2.2.2.1.symm | exact hA.2.2.2.2.1 | exact hA.2.2.2.2.1.symm |
        exact hA.2.2.2.2.2.1 | exact hA.2.2.2.2.2.1.symm | exact hA.2.2.2.2.2.2 | exact hA.2.2.2.2.2.2.symm
  · have hV := hValid (eU u).1
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp only [rawMap, absSlot] at hab ⊢ <;>
      first | exact (hab rfl).elim |
        exact hV.2.2.2.2.1 | exact hV.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.1 | exact hV.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.2.2.1 | exact hV.2.2.2.2.2.2.2.2.2.2.2.1.symm |
        exact hV.2.2.2.2.2.2.2.2.2.2.2.2 | exact hV.2.2.2.2.2.2.2.2.2.2.2.2.symm

/-! ### Section 4: Bad-vertex 4-cliques, 2-degenerate OffPack embedding, and CliqueScaffold -/

private lemma bad_vertex_cliques {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) {ε₂ σ : ℝ} (hε₂ : 0 < ε₂) (hε₂le : ε₂ ≤ 1 / 8)
    (hσ_eq : σ = ε₂ / 10000) (hn_ge : 2000 / ε₂ ≤ (n : ℝ))
    (hH : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1)
    (hP_card : P.card = (n + 3) / 4)
    (hP_edges : ((H.interedges P P).card : ℝ) ≤ σ ^ 2 * (n : ℝ) ^ 2)
    (hP_cut : (Rel.interedges (fun x y => ¬ H.Adj x y) P Pᶜ).card ≤ (H.interedges P P).card)
    (hmatch : ∀ S : Finset (Fin n), Disjoint P S → S.card ≤ P.card →
      ∃ f : S ↪ P, ∀ v : S, H.Adj v (f v))
    (hextend : ∀ D : Finset (Fin n), (D.card : ℝ) ≤ (ε₂ / 2) * (n : ℝ) → ∀ x y : Fin n,
      ∃ a b : Fin n, a ∉ P ∪ D ∧ b ∉ P ∪ D ∧
        H.Adj x a ∧ H.Adj x b ∧ H.Adj y a ∧ H.Adj y b ∧ H.Adj a b) :
    let B : Finset (Fin n) := P.filter fun x => σ * (n : ℝ) < ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ)
    let B' : Finset (Fin n) := Pᶜ.filter fun y => σ * (n : ℝ) < ((P.filter fun x => ¬ H.Adj x y).card : ℝ)
    ∃ (t : ℕ) (cl : Fin t × Fin 4 ↪ Fin n),
      (t : ℝ) ≤ 2 * σ * (n : ℝ) ∧
      (∀ i : Fin t, cl (i, 0) ∈ P) ∧
      (∀ i : Fin t, ∀ a : Fin 4, a ≠ 0 → cl (i, a) ∉ P) ∧
      (∀ i : Fin t, ∀ a b : Fin 4, a ≠ b → H.Adj (cl (i, a)) (cl (i, b))) ∧
      (B ⊆ (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0)) ∧
      (B' ⊆ (Finset.univ : Finset (Fin t)).image fun i => cl (i, 1)) := by
  intro B B'
  have hσ0 : 0 < σ := by rw [hσ_eq]; positivity
  have hσ_le : σ ≤ 1 / 80000 := by rw [hσ_eq]; linarith only [hε₂le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
  have hn_nat_ge : 16000 ≤ n := by
    have h1 : (16000 : ℝ) ≤ 2000 / ε₂ := by
      rw [le_div_iff₀ hε₂]; linarith only [hε₂le]
    have h2 : (16000 : ℝ) ≤ (n : ℝ) := h1.trans hn_ge
    exact_mod_cast h2
  have hcut_sum : ∑ x ∈ P, ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) ≤ σ ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : (Rel.interedges (fun x y => ¬ H.Adj x y) P Pᶜ).card =
        ∑ x ∈ P, (Pᶜ.filter fun y => ¬ H.Adj x y).card :=
      OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1.card_interedges_eq_sum
        (fun x y => ¬ H.Adj x y) P Pᶜ
    have h2 : ((∑ x ∈ P, (Pᶜ.filter fun y => ¬ H.Adj x y).card : ℕ) : ℝ) ≤ ((H.interedges P P).card : ℝ) := by
      rw [← h1]; exact Nat.cast_le.mpr hP_cut
    push_cast at h2
    exact h2.trans hP_edges
  have hB_card : (B.card : ℝ) ≤ σ * (n : ℝ) := by
    have hlo : (B.card : ℝ) * (σ * (n : ℝ)) ≤
        ∑ x ∈ P, ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) := by
      calc (B.card : ℝ) * (σ * (n : ℝ))
          = ∑ _x ∈ B, σ * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ B, ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x ∈ P, ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hcomb : (B.card : ℝ) * (σ * (n : ℝ)) ≤ (σ * (n : ℝ)) * (σ * (n : ℝ)) := by
      have hsq : σ ^ 2 * (n : ℝ) ^ 2 = (σ * (n : ℝ)) * (σ * (n : ℝ)) := by ring
      linarith only [hlo, hcut_sum, hsq]
    exact le_of_mul_le_mul_right hcomb (mul_pos hσ0 hn_pos)
  have hB'_card : (B'.card : ℝ) ≤ σ * (n : ℝ) := by
    have hswap : ∑ y ∈ Pᶜ, ((P.filter fun x => ¬ H.Adj x y).card : ℝ) =
        ∑ x ∈ P, ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) := by
      have hnat : ∑ y ∈ Pᶜ, (P.filter fun x => ¬ H.Adj x y).card =
          ∑ x ∈ P, (Pᶜ.filter fun y => ¬ H.Adj x y).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hnat
    have hlo : (B'.card : ℝ) * (σ * (n : ℝ)) ≤
        ∑ y ∈ Pᶜ, ((P.filter fun x => ¬ H.Adj x y).card : ℝ) := by
      calc (B'.card : ℝ) * (σ * (n : ℝ))
          = ∑ _y ∈ B', σ * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ B', ((P.filter fun x => ¬ H.Adj x y).card : ℝ) :=
            Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.le
        _ ≤ ∑ y ∈ Pᶜ, ((P.filter fun x => ¬ H.Adj x y).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hcomb : (B'.card : ℝ) * (σ * (n : ℝ)) ≤ (σ * (n : ℝ)) * (σ * (n : ℝ)) := by
      have hsq : σ ^ 2 * (n : ℝ) ^ 2 = (σ * (n : ℝ)) * (σ * (n : ℝ)) := by ring
      linarith only [hlo, hswap, hcut_sum, hsq]
    exact le_of_mul_le_mul_right hcomb (mul_pos hσ0 hn_pos)
  -- Step 1: Match B' into P via CrossMatching
  have hB'_le_P : B'.card ≤ P.card := by
    have h1 : (B'.card : ℝ) ≤ (P.card : ℝ) := by
      have hP_lo : (n : ℝ) / 4 ≤ (P.card : ℝ) := by
        have : n ≤ 4 * P.card := by omega
        have : (n : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast this
        linarith only [this]
      nlinarith only [hB'_card, hσ_le, hP_lo, hn_pos]
    exact_mod_cast h1
  have hdisj_B' : Disjoint P B' :=
    Finset.disjoint_left.mpr fun x hxP hxB' =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp hxB').1) hxP
  obtain ⟨fB', hfB'⟩ := hmatch B' hdisj_B' hB'_le_P
  let M_P : Finset (Fin n) := Finset.univ.image fun y : B' => (fB' y).1
  let B_rem : Finset (Fin n) := B \ M_P
  -- Step 2: Greedily match B_rem into Pᶜ \ B'
  have hmatch_Brem : ∀ S : Finset (Fin n), S ⊆ B_rem →
      ∃ g : S ↪ Fin n, (∀ x : S, g x ∉ P ∧ g x ∉ B' ∧ H.Adj x.1 (g x)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim, fun x => (Finset.notMem_empty x.1 x.2).elim⟩,
        fun x => (Finset.notMem_empty x.1 x.2).elim⟩
    | @insert x S' hxS' ih =>
      intro hsub
      have hS'_sub : S' ⊆ B_rem := (Finset.subset_insert x S').trans hsub
      obtain ⟨g', hg'⟩ := ih hS'_sub
      let Forb : Finset (Fin n) := P ∪ B' ∪ (Finset.univ.image g')
      have hForb_lt : Forb.card < (H.neighborFinset x).card := by
        have hS'_le_B : S'.card ≤ B.card := Finset.card_le_card (hS'_sub.trans Finset.sdiff_subset)
        have hForb_le : Forb.card ≤ P.card + B'.card + S'.card := by
          have h1 : Forb.card ≤ P.card + B'.card + (Finset.univ.image g').card :=
            (Finset.card_union_le (P ∪ B') _).trans (Nat.add_le_add_right (Finset.card_union_le P B') _)
          have h2 : (Finset.univ.image g').card = S'.card := by
            rw [Finset.card_image_of_injective _ g'.injective]; simp
          omega
        have hdeg_x : 3 * n ≤ 4 * (H.neighborFinset x).card + 1 := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using hH x
        have hForbR : (Forb.card : ℝ) ≤ (P.card : ℝ) + (B'.card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast hForb_le.trans (Nat.add_le_add_left hS'_le_B _)
        have hP_hi : (P.card : ℝ) ≤ (n : ℝ) / 4 + 1 := by
          have : 4 * P.card ≤ n + 3 := by omega
          have : 4 * (P.card : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast this
          linarith only [this]
        have hdegR : (3 * (n : ℝ) - 1) / 4 ≤ ((H.neighborFinset x).card : ℝ) := by
          have : 3 * (n : ℝ) ≤ 4 * ((H.neighborFinset x).card : ℝ) + 1 := by exact_mod_cast hdeg_x
          linarith only [this]
        have hltR : (Forb.card : ℝ) < ((H.neighborFinset x).card : ℝ) := by
          have h16 : (16000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nat_ge
          nlinarith only [hForbR, hP_hi, hB_card, hB'_card, hdegR, hσ_le, h16]
        exact Nat.cast_lt.mp hltR
      have hcand_ne : (H.neighborFinset x \ Forb).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
        not_lt_of_ge (Finset.card_le_card h) hForb_lt
      obtain ⟨y_new, hy_new⟩ := hcand_ne
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy_new
      have hy_notP : y_new ∉ P := fun h => hy_new.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hy_notB' : y_new ∉ B' := fun h => hy_new.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hy_notImg : y_new ∉ Finset.univ.image g' := fun h => hy_new.2 (Finset.mem_union_right _ h)
      let gFun : ↥(insert x S') → Fin n := fun z =>
        if hz : z.1 = x then y_new else g' ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
      have hg_inj : Function.Injective gFun := by
        intro z₁ z₂ hz
        dsimp only [gFun] at hz
        by_cases h1 : z₁.1 = x <;> by_cases h2 : z₂.1 = x
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [dif_pos h1, dif_neg h2] at hz
          exact (hy_notImg (hz ▸ Finset.mem_image_of_mem g' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_pos h2] at hz
          exact (hy_notImg (hz.symm ▸ Finset.mem_image_of_mem g' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_neg h2] at hz
          have heq := g'.injective hz
          have hval : z₁.1 = z₂.1 := congrArg (fun w : S' => w.1) heq
          exact Subtype.ext hval
      refine ⟨⟨gFun, hg_inj⟩, fun z => ?_⟩
      simp only [Function.Embedding.coeFn_mk, gFun]
      by_cases hz : z.1 = x
      · simp only [dif_pos hz]; rw [hz]; exact ⟨hy_notP, hy_notB', hy_new.1⟩
      · simp only [dif_neg hz]; exact hg' ⟨z.1, (Finset.mem_insert.mp z.2).resolve_left hz⟩
  obtain ⟨gBrem, hgBrem⟩ := hmatch_Brem B_rem Subset.rfl
  -- Step 3: Combine into t = B'.card + B_rem.card pairs (p i, q i) ∈ P × Pᶜ
  let t : ℕ := B'.card + B_rem.card
  have ht_le : (t : ℝ) ≤ 2 * σ * (n : ℝ) := by
    have h1 : B_rem.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (t : ℝ) ≤ (B'.card : ℝ) + (B.card : ℝ) := by
      dsimp only [t]; exact_mod_cast Nat.add_le_add_left h1 B'.card
    linarith only [h2, hB_card, hB'_card]
  let eB' : Fin B'.card ≃ B' := (Finset.equivFin B').symm
  let eBr : Fin B_rem.card ≃ B_rem := (Finset.equivFin B_rem).symm
  let eIdx : Fin t ≃ B' ⊕ B_rem := finSumFinEquiv.symm.trans (Equiv.sumCongr eB' eBr)
  let pFun : Fin t → Fin n := fun i => match eIdx i with
    | Sum.inl y => (fB' y).1
    | Sum.inr x => x.1
  let qFun : Fin t → Fin n := fun i => match eIdx i with
    | Sum.inl y => y.1
    | Sum.inr x => gBrem x
  have hp_inj : Function.Injective pFun := by
    intro i₁ i₂ h
    apply eIdx.injective
    dsimp only [pFun] at h
    cases h1 : eIdx i₁ with
    | inl y₁ =>
      cases h2 : eIdx i₂ with
      | inl y₂ => rw [h1, h2] at h; exact congrArg Sum.inl (fB'.injective (Subtype.ext h))
      | inr x₂ =>
        rw [h1, h2] at h; dsimp only at h
        have hxM : x₂.1 ∈ M_P := by
          rw [← h]; exact Finset.mem_image_of_mem (fun y : B' => (fB' y).1) (Finset.mem_univ y₁)
        exact ((Finset.mem_sdiff.mp x₂.2).2 hxM).elim
    | inr x₁ =>
      cases h2 : eIdx i₂ with
      | inl y₂ =>
        rw [h1, h2] at h; dsimp only at h
        have hxM : x₁.1 ∈ M_P := by
          rw [h]; exact Finset.mem_image_of_mem (fun y : B' => (fB' y).1) (Finset.mem_univ y₂)
        exact ((Finset.mem_sdiff.mp x₁.2).2 hxM).elim
      | inr x₂ => rw [h1, h2] at h; exact congrArg Sum.inr (Subtype.ext h)
  have hq_inj : Function.Injective qFun := by
    intro i₁ i₂ h
    apply eIdx.injective
    dsimp only [qFun] at h
    cases h1 : eIdx i₁ with
    | inl y₁ =>
      cases h2 : eIdx i₂ with
      | inl y₂ => rw [h1, h2] at h; exact congrArg Sum.inl (Subtype.ext h)
      | inr x₂ =>
        rw [h1, h2] at h; dsimp only at h
        exact ((hgBrem x₂).2.1 (by rw [← h]; exact y₁.2)).elim
    | inr x₁ =>
      cases h2 : eIdx i₂ with
      | inl y₂ =>
        rw [h1, h2] at h; dsimp only at h
        exact ((hgBrem x₁).2.1 (by rw [h]; exact y₂.2)).elim
      | inr x₂ => rw [h1, h2] at h; exact congrArg Sum.inr (gBrem.injective h)
  have hp_inP : ∀ i : Fin t, pFun i ∈ P := fun i => by
    dsimp only [pFun]
    cases eIdx i with
    | inl y => exact (fB' y).2
    | inr x => exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1
  have hq_notP : ∀ i : Fin t, qFun i ∉ P := fun i => by
    dsimp only [qFun]
    cases eIdx i with
    | inl y => exact Finset.mem_compl.mp (Finset.mem_filter.mp y.2).1
    | inr x => exact (hgBrem x).1
  have hpq_adj : ∀ i : Fin t, H.Adj (pFun i) (qFun i) := fun i => by
    dsimp only [pFun, qFun]
    cases eIdx i with
    | inl y => exact (hfB' y).symm
    | inr x => exact (hgBrem x).2.2
  -- Step 4: Greedily extend each pair (pFun i, qFun i) to a 4-clique via hextend
  let Qset : Finset (Fin n) := Finset.univ.image qFun
  have hext_ind : ∀ (r : ℕ) (hr : r ≤ t),
      ∃ ab : Fin r × Fin 2 ↪ Fin n,
        (∀ j : Fin r, ∀ c : Fin 2, ab (j, c) ∉ P ∧ ab (j, c) ∉ Qset) ∧
        (∀ j : Fin r,
          let i : Fin t := ⟨j.1, lt_of_lt_of_le j.2 hr⟩
          H.Adj (pFun i) (ab (j, 0)) ∧ H.Adj (pFun i) (ab (j, 1)) ∧
          H.Adj (qFun i) (ab (j, 0)) ∧ H.Adj (qFun i) (ab (j, 1)) ∧
          H.Adj (ab (j, 0)) (ab (j, 1))) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨⟨fun z => Fin.elim0 z.1, fun z => Fin.elim0 z.1⟩, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ r ih =>
      intro hr
      obtain ⟨ab', hab'_out, hab'_adj⟩ := ih (Nat.le_of_succ_le hr)
      let D : Finset (Fin n) := Qset ∪ Finset.univ.image ab'
      have hD_le : (D.card : ℝ) ≤ (ε₂ / 2) * (n : ℝ) := by
        have h1 : D.card ≤ Qset.card + (Finset.univ.image ab').card := Finset.card_union_le _ _
        have h2 : Qset.card = t := by rw [Finset.card_image_of_injective _ hq_inj]; simp
        have h3 : (Finset.univ.image ab').card = 2 * r := by
          rw [Finset.card_image_of_injective _ ab'.injective]; simp [mul_comm]
        have h4 : D.card ≤ 3 * t := by omega
        have h4R : (D.card : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast h4
        have h6σ : 6 * σ ≤ ε₂ / 2 := by rw [hσ_eq]; linarith only [hε₂]
        have h5 := mul_le_mul_of_nonneg_right h6σ hn_pos.le
        linarith only [h4R, ht_le, h5]
      let i_last : Fin t := ⟨r, hr⟩
      obtain ⟨a, b, ha_out, hb_out, hpa, hpb, hqa, hqb, hab⟩ := hextend D hD_le (pFun i_last) (qFun i_last)
      have ha_notP : a ∉ P := fun h => ha_out (Finset.mem_union_left _ h)
      have hb_notP : b ∉ P := fun h => hb_out (Finset.mem_union_left _ h)
      have ha_notQ : a ∉ Qset := fun h => ha_out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hb_notQ : b ∉ Qset := fun h => hb_out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have ha_notImg : a ∉ Finset.univ.image ab' := fun h => ha_out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hb_notImg : b ∉ Finset.univ.image ab' := fun h => hb_out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hab_ne : a ≠ b := H.ne_of_adj hab
      let abFun : Fin (r + 1) × Fin 2 → Fin n := fun ⟨j, c⟩ =>
        if hj : j = Fin.last r then (if c = 0 then a else b)
        else ab' (⟨j.1, by have := j.2; have : j.1 ≠ r := fun h => hj (Fin.ext h); omega⟩, c)
      have hab_inj : Function.Injective abFun := by
        rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
        simp only [abFun] at h
        by_cases h1 : j₁ = Fin.last r <;> by_cases h2 : j₂ = Fin.last r
        · simp only [dif_pos h1, dif_pos h2] at h
          subst h1; subst h2
          fin_cases c₁ <;> fin_cases c₂
          · rfl
          · exact (hab_ne h).elim
          · exact (hab_ne h.symm).elim
          · rfl
        · simp only [dif_pos h1, dif_neg h2] at h
          by_cases hc1 : c₁ = 0
          · simp only [if_pos hc1] at h
            exact (ha_notImg (h ▸ Finset.mem_image_of_mem ab' (Finset.mem_univ _))).elim
          · simp only [if_neg hc1] at h
            exact (hb_notImg (h ▸ Finset.mem_image_of_mem ab' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_pos h2] at h
          by_cases hc2 : c₂ = 0
          · simp only [if_pos hc2] at h
            exact (ha_notImg (h.symm ▸ Finset.mem_image_of_mem ab' (Finset.mem_univ _))).elim
          · simp only [if_neg hc2] at h
            exact (hb_notImg (h.symm ▸ Finset.mem_image_of_mem ab' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_neg h2] at h
          have heq := ab'.injective h
          have hj : j₁ = j₂ := Fin.ext (congrArg (fun p : Fin r × Fin 2 => p.1.1) heq)
          have hc : c₁ = c₂ := congrArg Prod.snd heq
          subst hj; subst hc; rfl
      refine ⟨⟨abFun, hab_inj⟩, fun j c => ?_, fun j => ?_⟩
      · simp only [Function.Embedding.coeFn_mk, abFun]
        by_cases hj : j = Fin.last r
        · simp only [dif_pos hj]
          by_cases hc : c = 0
          · simp only [if_pos hc]; exact ⟨ha_notP, ha_notQ⟩
          · simp only [if_neg hc]; exact ⟨hb_notP, hb_notQ⟩
        · simp only [dif_neg hj]; exact hab'_out _ c
      · by_cases hj : j = Fin.last r
        · subst hj; simpa [abFun, i_last] using ⟨hpa, hpb, hqa, hqb, hab⟩
        · have hjlt : j.1 < r := by have := j.2; have : j.1 ≠ r := fun h => hj (Fin.ext h); omega
          simpa [abFun, hj] using hab'_adj ⟨j.1, hjlt⟩
  obtain ⟨ab, hab_out, hab_adj⟩ := hext_ind t le_rfl
  let clFun : Fin t × Fin 4 → Fin n := fun ⟨i, a⟩ =>
    match a with
    | 0 => pFun i
    | 1 => qFun i
    | 2 => ab (i, 0)
    | 3 => ab (i, 1)
  have hcl_inj : Function.Injective clFun := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    fin_cases a₁ <;> fin_cases a₂ <;> simp only [clFun] at h
    · exact Prod.ext (hp_inj h) rfl
    · exact (hq_notP i₂ (h ▸ hp_inP i₁)).elim
    · exact ((hab_out i₂ 0).1 (h ▸ hp_inP i₁)).elim
    · exact ((hab_out i₂ 1).1 (h ▸ hp_inP i₁)).elim
    · exact (hq_notP i₁ (h.symm ▸ hp_inP i₂)).elim
    · exact Prod.ext (hq_inj h) rfl
    · exact ((hab_out i₂ 0).2 (h ▸ Finset.mem_image_of_mem qFun (Finset.mem_univ i₁))).elim
    · exact ((hab_out i₂ 1).2 (h ▸ Finset.mem_image_of_mem qFun (Finset.mem_univ i₁))).elim
    · exact ((hab_out i₁ 0).1 (h.symm ▸ hp_inP i₂)).elim
    · exact ((hab_out i₁ 0).2 (h.symm ▸ Finset.mem_image_of_mem qFun (Finset.mem_univ i₂))).elim
    · exact Prod.ext (Prod.mk.inj (ab.injective h)).1 rfl
    · exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj (ab.injective h)).2 |>.elim
    · exact ((hab_out i₁ 1).1 (h.symm ▸ hp_inP i₂)).elim
    · exact ((hab_out i₁ 1).2 (h.symm ▸ Finset.mem_image_of_mem qFun (Finset.mem_univ i₂))).elim
    · exact (by decide : (1 : Fin 2) ≠ 0) (Prod.mk.inj (ab.injective h)).2 |>.elim
    · exact Prod.ext (Prod.mk.inj (ab.injective h)).1 rfl
  refine ⟨t, ⟨clFun, hcl_inj⟩, ht_le, fun i => hp_inP i, ?_, ?_, ?_, ?_⟩
  · intro i a ha
    fin_cases a
    · exact (ha rfl).elim
    · exact hq_notP i
    · exact (hab_out i 0).1
    · exact (hab_out i 1).1
  · intro i a b hab
    have hA := hab_adj i
    fin_cases a <;> fin_cases b <;> simp only [clFun] at hab ⊢
    · exact (hab rfl).elim
    · exact hpq_adj i
    · exact hA.1
    · exact hA.2.1
    · exact (hpq_adj i).symm
    · exact (hab rfl).elim
    · exact hA.2.2.1
    · exact hA.2.2.2.1
    · exact hA.1.symm
    · exact hA.2.2.1.symm
    · exact (hab rfl).elim
    · exact hA.2.2.2.2
    · exact hA.2.1.symm
    · exact hA.2.2.2.1.symm
    · exact hA.2.2.2.2.symm
    · exact (hab rfl).elim
  · intro x hxB
    by_cases hxM : x ∈ M_P
    · rcases Finset.mem_image.mp hxM with ⟨y, -, rfl⟩
      refine Finset.mem_image.mpr ⟨eIdx.symm (Sum.inl y), Finset.mem_univ _, ?_⟩
      simp [clFun, pFun]
    · have hxBr : x ∈ B_rem := Finset.mem_sdiff.mpr ⟨hxB, hxM⟩
      refine Finset.mem_image.mpr ⟨eIdx.symm (Sum.inr ⟨x, hxBr⟩), Finset.mem_univ _, ?_⟩
      simp [clFun, pFun]
  · intro y hyB'
    refine Finset.mem_image.mpr ⟨eIdx.symm (Sum.inl ⟨y, hyB'⟩), Finset.mem_univ _, ?_⟩
    simp [clFun, qFun]

private lemma split_two_degenerate {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF3 : F.maxDegree ≤ 3) (V : Finset (Fin n)) :
    ∃ I₁ : Finset (Fin n),
      I₁ ⊆ V ∧ I₁.card = (V.card + 3) / 4 ∧
      (∀ u ∈ I₁, ∀ v ∈ I₁, ¬ F.Adj u v) ∧
      (∀ S : Finset (Fin n), S ⊆ V \ I₁ → S.Nonempty →
        ∃ v ∈ S, (S.filter (F.Adj v)).card ≤ 2) := by
  let d_P : ℕ := (V.card + 3) / 4
  -- Step 1: Take a maximal-cardinality independent subset I* of V
  let Inds : Finset (Finset (Fin n)) :=
    V.powerset.filter fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v
  have hInds_ne : Inds.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset V, by simp⟩⟩
  obtain ⟨Istar, hIstar_mem, hIstar_max⟩ := Finset.exists_max_image Inds Finset.card hInds_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hIstar_mem
  obtain ⟨hIstar_sub, hIstar_ind⟩ := hIstar_mem
  have hIstar_dom : ∀ v ∈ V, v ∉ Istar → ∃ u ∈ Istar, F.Adj u v := by
    intro v hvV hvnot
    by_contra hnone
    push Not at hnone
    have hins : insert v Istar ∈ Inds := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hvV, hIstar_sub⟩, fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact F.loopless.irrefl _
      · exact fun h => hnone b hb' h.symm
      · exact hnone a ha'
      · exact hIstar_ind a ha' b hb'
    have hle := hIstar_max (insert v Istar) hins
    rw [Finset.card_insert_of_notMem hvnot] at hle
    omega
  have hd_P_le_Istar : d_P ≤ Istar.card := by
    have hsub : V \ Istar ⊆ Istar.biUnion fun u => F.neighborFinset u := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      obtain ⟨u, hu, huv⟩ := hIstar_dom v hv.1 hv.2
      exact Finset.mem_biUnion.mpr ⟨u, hu, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
    have hcard_sdiff : (V \ Istar).card ≤ 3 * Istar.card := by
      calc (V \ Istar).card
          ≤ (Istar.biUnion fun u => F.neighborFinset u).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ Istar, (F.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Istar, 3 := Finset.sum_le_sum fun u _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact (F.degree_le_maxDegree u).trans hF3
        _ = 3 * Istar.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hadd := Finset.card_sdiff_add_card_eq_card hIstar_sub
    dsimp only [d_P]; omega
  -- Step 2: 3-regular connected components of F[V]
  let G₀ : SimpleGraph V := F.induce (V : Set (Fin n))
  let compOf (v : V) : Finset (Fin n) := (Finset.univ.filter (G₀.Reachable v)).image Subtype.val
  let Comps : Finset (Finset (Fin n)) :=
    (Finset.univ.image compOf).filter fun C => ∀ x ∈ C, (V.filter (F.Adj x)).card = 3
  have hcomp_mem : ∀ v : V, v.1 ∈ compOf v := fun v =>
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩, rfl⟩
  have hcomp_sub : ∀ v : V, compOf v ⊆ V := fun v x hx => by
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
  have hcomp_eq_or_disj : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨v₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨v₂, -, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨w₂, hw₂, hw_eq⟩
    have hw12 : w₁ = w₂ := Subtype.ext hw_eq.symm
    subst hw12
    have hr₁ : G₀.Reachable v₁ w₁ := (Finset.mem_filter.mp hw₁).2
    have hr₂ : G₀.Reachable v₂ w₁ := (Finset.mem_filter.mp hw₂).2
    have hr12 : G₀.Reachable v₁ v₂ := hr₁.trans hr₂.symm
    apply hne
    ext z
    simp only [compOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hr, hz⟩ => ⟨w, hr12.symm.trans hr, hz⟩,
      fun ⟨w, hr, hz⟩ => ⟨w, hr12.trans hr, hz⟩⟩
  have hcomp_card_ge4 : ∀ C ∈ Comps, 4 ≤ C.card := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, -, rfl⟩
    have hdeg3 : (V.filter (F.Adj v.1)).card = 3 := (Finset.mem_filter.mp hC).2 v.1 (hcomp_mem v)
    have hsub : insert v.1 (V.filter (F.Adj v.1)) ⊆ compOf v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hcomp_mem v
      · rw [Finset.mem_filter] at hx'
        exact Finset.mem_image.mpr ⟨⟨x, hx'.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.reachable hx'.2⟩, rfl⟩
    have hv_not : v.1 ∉ V.filter (F.Adj v.1) := fun h => F.loopless.irrefl _ (Finset.mem_filter.mp h).2
    have h4 : (insert v.1 (V.filter (F.Adj v.1))).card = 4 := by
      rw [Finset.card_insert_of_notMem hv_not, hdeg3]
    exact h4 ▸ Finset.card_le_card hsub
  have hcomp_hits_Istar : ∀ C ∈ Comps, (C ∩ Istar).Nonempty := by
    intro C hC
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, -, rfl⟩
    by_cases hv : v.1 ∈ Istar
    · exact ⟨v.1, Finset.mem_inter.mpr ⟨hcomp_mem v, hv⟩⟩
    · obtain ⟨u, huI, huv⟩ := hIstar_dom v.1 v.2 hv
      have huC : u ∈ compOf v := Finset.mem_image.mpr ⟨⟨u, hIstar_sub huI⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.reachable huv.symm⟩, rfl⟩
      exact ⟨u, Finset.mem_inter.mpr ⟨huC, huI⟩⟩
  let rep : { C : Finset (Fin n) // C ∈ Comps } → Fin n := fun C =>
    (hcomp_hits_Istar C.1 C.2).choose
  have hrep_mem : ∀ C (h : C ∈ Comps), rep ⟨C, h⟩ ∈ C ∧ rep ⟨C, h⟩ ∈ Istar := fun C h =>
    Finset.mem_inter.mp (hcomp_hits_Istar C h).choose_spec
  let I_min : Finset (Fin n) := Comps.attach.image rep
  have hImin_sub : I_min ⊆ Istar := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨C, -, rfl⟩
    exact (hrep_mem C.1 C.2).2
  have hImin_card : I_min.card ≤ d_P := by
    have h4C : 4 * Comps.card ≤ V.card := by
      have hdisjC : (Comps : Set (Finset (Fin n))).PairwiseDisjoint id :=
        fun C₁ hC₁ C₂ hC₂ hne => hcomp_eq_or_disj C₁ hC₁ C₂ hC₂ hne
      have hbi_sub : Comps.biUnion id ⊆ V := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v, -, rfl⟩
        exact hcomp_sub v hxC
      calc 4 * Comps.card = ∑ _C ∈ Comps, 4 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Comps, C.card := Finset.sum_le_sum hcomp_card_ge4
        _ = (Comps.biUnion id).card := (Finset.card_biUnion hdisjC).symm
        _ ≤ V.card := Finset.card_le_card hbi_sub
    have hle : I_min.card ≤ Comps.card := by
      calc I_min.card ≤ Comps.attach.card := Finset.card_image_le
        _ = Comps.card := Finset.card_attach
    dsimp only [d_P]; omega
  -- Pad I_min to I₁ ⊆ Istar of exact size d_P
  have hpad_le : d_P - I_min.card ≤ (Istar \ I_min).card := by
    have := Finset.card_sdiff_add_card_eq_card hImin_sub
    omega
  obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hpad_le
  let I₁ : Finset (Fin n) := I_min ∪ Pad
  have hdisj_pad : Disjoint I_min Pad :=
    Finset.disjoint_sdiff.mono_right hPad_sub
  have hI₁_sub_Istar : I₁ ⊆ Istar := Finset.union_subset hImin_sub (hPad_sub.trans Finset.sdiff_subset)
  have hI₁_card : I₁.card = d_P := by
    rw [Finset.card_union_of_disjoint hdisj_pad, hPad_card]; omega
  refine ⟨I₁, hI₁_sub_Istar.trans hIstar_sub, hI₁_card,
    fun u hu v hv => hIstar_ind u (hI₁_sub_Istar hu) v (hI₁_sub_Istar hv), ?_⟩
  -- Prove V \ I₁ is 2-degenerate
  intro S hS_sub hS_ne
  by_contra hno
  push Not at hno
  have hS_deg3 : ∀ v ∈ S, (V.filter (F.Adj v)).card = 3 ∧ V.filter (F.Adj v) ⊆ S := by
    intro v hvS
    have h1 : 3 ≤ (S.filter (F.Adj v)).card := hno v hvS
    have h2 : S.filter (F.Adj v) ⊆ V.filter (F.Adj v) :=
      Finset.filter_subset_filter _ (hS_sub.trans Finset.sdiff_subset)
    have h3 : (V.filter (F.Adj v)).card ≤ 3 := by
      have hsub_n : V.filter (F.Adj v) ⊆ F.neighborFinset v := fun w hw =>
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card hsub_n).trans
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (F.degree_le_maxDegree v).trans hF3)
    have heq_card : (S.filter (F.Adj v)).card = (V.filter (F.Adj v)).card := by
      have := Finset.card_le_card h2; omega
    have heq_set : S.filter (F.Adj v) = V.filter (F.Adj v) := Finset.eq_of_subset_of_card_le h2 heq_card.ge
    refine ⟨by omega, heq_set ▸ Finset.filter_subset _ _⟩
  obtain ⟨v₀, hv₀S⟩ := hS_ne
  have hv₀V : v₀ ∈ V := (Finset.mem_sdiff.mp (hS_sub hv₀S)).1
  have hwalk_in_S : ∀ {a b : V}, G₀.Walk a b → a.1 ∈ S → b.1 ∈ S := by
    intro a b walk
    induction walk with
    | nil => intro h; exact h
    | @cons x y z hxy _ ih =>
      intro hxS
      have hyS : y.1 ∈ S := (hS_deg3 x.1 hxS).2 (Finset.mem_filter.mpr ⟨y.2, hxy⟩)
      exact ih hyS
  have hcomp_sub_S : compOf ⟨v₀, hv₀V⟩ ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    obtain ⟨walk⟩ := (Finset.mem_filter.mp hw).2
    exact hwalk_in_S walk hv₀S
  have hC_in_Comps : compOf ⟨v₀, hv₀V⟩ ∈ Comps :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem compOf (Finset.mem_univ _),
      fun x hx => (hS_deg3 x (hcomp_sub_S hx)).1⟩
  have hrep_in_S : rep ⟨compOf ⟨v₀, hv₀V⟩, hC_in_Comps⟩ ∈ S := hcomp_sub_S (hrep_mem _ hC_in_Comps).1
  have hrep_in_I₁ : rep ⟨compOf ⟨v₀, hv₀V⟩, hC_in_Comps⟩ ∈ I₁ :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem rep (Finset.mem_attach Comps ⟨compOf ⟨v₀, hv₀V⟩, hC_in_Comps⟩))
  exact (Finset.mem_sdiff.mp (hS_sub hrep_in_S)).2 hrep_in_I₁

private lemma embed_two_degenerate_into_pool {n : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj]
    (P Pool I₁ S_all : Finset (Fin n)) {σ ε₂ : ℝ}
    (hε₂ : 0 < ε₂) (hε₂le : ε₂ ≤ 1 / 8) (hσ_eq : σ = ε₂ / 10000)
    (hn_ge : 2000 / ε₂ ≤ (n : ℝ))
    (hF3 : F.maxDegree ≤ 3)
    (hP_card : P.card = (n + 3) / 4)
    (hP_deg : ∀ v ∉ P, 2 * (n - P.card) ≤ 3 * (H.neighborFinset v \ P).card + 1)
    (hPool_sub : Pool ⊆ Pᶜ)
    (hPool_card : (n - P.card : ℝ) - 6 * σ * (n : ℝ) ≤ (Pool.card : ℝ))
    (hS_card : (S_all.card : ℝ) ≤ (ε₂ / 100) * (n : ℝ))
    (hS_disj : Disjoint I₁ S_all)
    (hS_deg : ∀ T : Finset (Fin n), T ⊆ S_all → T.Nonempty →
      ∃ v ∈ T, (T.filter (F.Adj v)).card ≤ 2)
    (g_P : I₁ → Fin n)
    (hgP_good : ∀ u : I₁, g_P u ∈ P ∧ ((Pᶜ.filter fun y => ¬ H.Adj (g_P u) y).card : ℝ) ≤ σ * (n : ℝ)) :
    ∀ T : Finset (Fin n), T ⊆ S_all →
      ∃ g_Q : T ↪ Fin n,
        (∀ v : T, g_Q v ∈ Pool) ∧
        (∀ u v : T, F.Adj u.1 v.1 → H.Adj (g_Q u) (g_Q v)) ∧
        (∀ u : I₁, ∀ v : T, F.Adj u.1 v.1 → H.Adj (g_P u) (g_Q v)) := by
  intro T
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h m ih =>
    intro hT_sub
    by_cases hT_emp : T = ∅
    · subst hT_emp
      exact ⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim, fun x => (Finset.notMem_empty x.1 x.2).elim⟩,
        fun x => (Finset.notMem_empty x.1 x.2).elim,
        fun x => (Finset.notMem_empty x.1 x.2).elim,
        fun _ x => (Finset.notMem_empty x.1 x.2).elim⟩
    · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_emp
      obtain ⟨v, hvT, hv_deg2⟩ := hS_deg T hT_sub hT_ne
      let T' : Finset (Fin n) := T.erase v
      have hT'_card : T'.card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvT
      obtain ⟨g', hg'_pool, hg'_adj, hg'_cross⟩ := ih T'.card hT'_card T' rfl ((Finset.erase_subset v T).trans hT_sub)
      -- Count forbidden vertices in Pool for placing v
      let N_T' : Finset T' := Finset.univ.filter fun u : T' => F.Adj v u.1
      let N_I₁ : Finset I₁ := Finset.univ.filter fun w : I₁ => F.Adj v w.1
      have hNT'_le : N_T'.card ≤ 2 := by
        have hsub : N_T'.image Subtype.val ⊆ T.filter (F.Adj v) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase u.2, (Finset.mem_filter.mp hu).2⟩
        rw [← Finset.card_image_of_injective N_T' Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans hv_deg2
      have hNI₁_le : N_I₁.card ≤ 3 := by
        have hsub : N_I₁.image Subtype.val ⊆ F.neighborFinset v := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
        rw [← Finset.card_image_of_injective N_I₁ Subtype.val_injective]
        exact (Finset.card_le_card hsub).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (F.degree_le_maxDegree v).trans hF3)
      let Used : Finset (Fin n) := Finset.univ.image g'
      let BadQ : Finset (Fin n) := N_T'.biUnion fun u => Pool.filter fun y => ¬ H.Adj (g' u) y
      let BadP : Finset (Fin n) := N_I₁.biUnion fun w => Pool.filter fun y => ¬ H.Adj (g_P w) y
      have hBadQ_le : (BadQ.card : ℝ) ≤ 2 * ((n - P.card : ℝ) / 3 + 1) := by
        have h1 : BadQ.card ≤ ∑ u ∈ N_T', (Pool.filter fun y => ¬ H.Adj (g' u) y).card :=
          Finset.card_biUnion_le
        have h1R : (BadQ.card : ℝ) ≤ ∑ u ∈ N_T', ((Pool.filter fun y => ¬ H.Adj (g' u) y).card : ℝ) := by
          exact_mod_cast h1
        have heach : ∀ u ∈ N_T', ((Pool.filter fun y => ¬ H.Adj (g' u) y).card : ℝ) ≤
            (n - P.card : ℝ) / 3 + 1 := by
          intro u _
          have hgu_notP : g' u ∉ P := Finset.mem_compl.mp (hPool_sub (hg'_pool u))
          have hdeg_u := hP_deg (g' u) hgu_notP
          have hsub_compl : Pool.filter (fun y => ¬ H.Adj (g' u) y) ⊆
              Pᶜ \ (H.neighborFinset (g' u) \ P) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            refine Finset.mem_sdiff.mpr ⟨hPool_sub hy.1, fun h => ?_⟩
            exact hy.2 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp h).1)
          have hsub_P : H.neighborFinset (g' u) \ P ⊆ Pᶜ := fun y hy =>
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2
          have hPc_card : Pᶜ.card = n - P.card := by simp [Finset.card_compl]
          have hsd := Finset.card_sdiff_add_card_eq_card hsub_P
          rw [hPc_card] at hsd
          have hle_nat : (Pool.filter fun y => ¬ H.Adj (g' u) y).card ≤
              (n - P.card) - (H.neighborFinset (g' u) \ P).card := by
            have := Finset.card_le_card hsub_compl; omega
          have hle_3 : 3 * (Pool.filter fun y => ¬ H.Adj (g' u) y).card ≤ (n - P.card) + 1 := by omega
          have hle_3R : 3 * ((Pool.filter fun y => ¬ H.Adj (g' u) y).card : ℝ) ≤ (n - P.card : ℝ) + 1 := by
            have hPn : P.card ≤ n := (Finset.card_le_univ P).trans (by simp)
            have hcast : ((n - P.card : ℕ) : ℝ) = (n : ℝ) - (P.card : ℝ) := Nat.cast_sub hPn
            have hnatR : 3 * ((Pool.filter fun y => ¬ H.Adj (g' u) y).card : ℝ) ≤
                ((n - P.card : ℕ) : ℝ) + 1 := by exact_mod_cast hle_3
            linarith only [hnatR, hcast]
          linarith only [hle_3R]
        calc (BadQ.card : ℝ)
            ≤ ∑ _u ∈ N_T', ((n - P.card : ℝ) / 3 + 1) := h1R.trans (Finset.sum_le_sum heach)
          _ = (N_T'.card : ℝ) * ((n - P.card : ℝ) / 3 + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * ((n - P.card : ℝ) / 3 + 1) := by
              have hPn : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ P).trans (by simp)
              have h2R : (N_T'.card : ℝ) ≤ 2 := by exact_mod_cast hNT'_le
              exact mul_le_mul_of_nonneg_right h2R (by linarith only [hPn])
      have hBadP_le : (BadP.card : ℝ) ≤ 3 * σ * (n : ℝ) := by
        have h1R : (BadP.card : ℝ) ≤ ∑ w ∈ N_I₁, ((Pool.filter fun y => ¬ H.Adj (g_P w) y).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have heach : ∀ w ∈ N_I₁, ((Pool.filter fun y => ¬ H.Adj (g_P w) y).card : ℝ) ≤ σ * (n : ℝ) := by
          intro w _
          have hsub : Pool.filter (fun y => ¬ H.Adj (g_P w) y) ⊆ Pᶜ.filter (fun y => ¬ H.Adj (g_P w) y) :=
            Finset.filter_subset_filter _ hPool_sub
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hgP_good w).2
        have hσ0 : 0 < σ := by rw [hσ_eq]; positivity
        have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
        calc (BadP.card : ℝ)
            ≤ ∑ _w ∈ N_I₁, σ * (n : ℝ) := h1R.trans (Finset.sum_le_sum heach)
          _ = (N_I₁.card : ℝ) * (σ * (n : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (σ * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hNI₁_le) (mul_nonneg hσ0.le hn0.le)
          _ = 3 * σ * (n : ℝ) := by ring
      have hUsed_le : (Used.card : ℝ) ≤ (ε₂ / 100) * (n : ℝ) := by
        have h1 : Used.card = T'.card := by rw [Finset.card_image_of_injective _ g'.injective]; simp
        have h2 : T'.card ≤ S_all.card := Finset.card_le_card ((Finset.erase_subset v T).trans hT_sub)
        rw [h1]; exact (Nat.cast_le.mpr h2).trans hS_card
      have hcand_ne : (Pool \ (Used ∪ BadQ ∪ BadP)).Nonempty := by
        apply Finset.sdiff_nonempty.mpr
        intro hsub
        have hle : (Pool.card : ℝ) ≤ (Used.card : ℝ) + (BadQ.card : ℝ) + (BadP.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge
        have h16k : (16000 : ℝ) ≤ (n : ℝ) := by
          have h1 : (16000 : ℝ) ≤ 2000 / ε₂ := by rw [le_div_iff₀ hε₂]; linarith only [hε₂le]
          exact h1.trans hn_ge
        have hPc_lo : (3 / 4) * (n : ℝ) - 1 ≤ (n : ℝ) - (P.card : ℝ) := by
          have : 4 * P.card ≤ n + 3 := by omega
          have : 4 * (P.card : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast this
          linarith only [this]
        have hσ_le : σ ≤ 1 / 80000 := by rw [hσ_eq]; linarith only [hε₂le]
        nlinarith only [hle, hPool_card, hUsed_le, hBadQ_le, hBadP_le, hPc_lo, hσ_le, hε₂le, h16k]
      obtain ⟨y_new, hy_new⟩ := hcand_ne
      rw [Finset.mem_sdiff] at hy_new
      have hy_pool : y_new ∈ Pool := hy_new.1
      have hy_notUsed : y_new ∉ Used := fun h => hy_new.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hy_notBadQ : y_new ∉ BadQ := fun h => hy_new.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hy_notBadP : y_new ∉ BadP := fun h => hy_new.2 (Finset.mem_union_right _ h)
      let gFun : T → Fin n := fun z =>
        if hz : z.1 = v then y_new else g' ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩
      have hg_inj : Function.Injective gFun := by
        intro z₁ z₂ hz
        simp only [gFun] at hz
        by_cases h1 : z₁.1 = v <;> by_cases h2 : z₂.1 = v
        · exact Subtype.ext (h1.trans h2.symm)
        · simp only [dif_pos h1, dif_neg h2] at hz
          exact (hy_notUsed (hz ▸ Finset.mem_image_of_mem g' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_pos h2] at hz
          exact (hy_notUsed (hz.symm ▸ Finset.mem_image_of_mem g' (Finset.mem_univ _))).elim
        · simp only [dif_neg h1, dif_neg h2] at hz
          have heq := g'.injective hz
          have hval : z₁.1 = z₂.1 := congrArg (fun w : T' => w.1) heq
          exact Subtype.ext hval
      refine ⟨⟨gFun, hg_inj⟩, ?_, ?_, ?_⟩
      · intro z
        simp only [Function.Embedding.coeFn_mk, gFun]
        by_cases hz : z.1 = v
        · simp only [dif_pos hz]; exact hy_pool
        · simp only [dif_neg hz]; exact hg'_pool _
      · intro z₁ z₂ hadj
        simp only [Function.Embedding.coeFn_mk, gFun]
        by_cases h1 : z₁.1 = v <;> by_cases h2 : z₂.1 = v
        · rw [h1, h2] at hadj; exact (F.loopless.irrefl v hadj).elim
        · simp only [dif_pos h1, dif_neg h2]
          by_contra hna
          apply hy_notBadQ
          refine Finset.mem_biUnion.mpr ⟨⟨z₂.1, Finset.mem_erase.mpr ⟨h2, z₂.2⟩⟩, ?_,
            Finset.mem_filter.mpr ⟨hy_pool, fun h => hna h.symm⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hadj⟩
        · simp only [dif_neg h1, dif_pos h2]
          by_contra hna
          apply hy_notBadQ
          refine Finset.mem_biUnion.mpr ⟨⟨z₁.1, Finset.mem_erase.mpr ⟨h1, z₁.2⟩⟩, ?_,
            Finset.mem_filter.mpr ⟨hy_pool, hna⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h2 ▸ hadj).symm⟩
        · simp only [dif_neg h1, dif_neg h2]
          exact hg'_adj _ _ hadj
      · intro w z hadj
        simp only [Function.Embedding.coeFn_mk, gFun]
        by_cases hz : z.1 = v
        · simp only [dif_pos hz]
          by_contra hna
          apply hy_notBadP
          refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz ▸ hadj).symm⟩,
            Finset.mem_filter.mpr ⟨hy_pool, hna⟩⟩
        · simp only [dif_neg hz]
          exact hg'_cross w _ hadj

private lemma build_scaffold_data {n k t : ℕ} (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj]
    (P : Finset (Fin n)) (q : Fin k × Fin 4 ↪ Fin n)
    (cl : Fin t × Fin 4 ↪ Fin n)
    {σ : ℝ} (hσ_le : σ ≤ 1 / 80000) (hn_pos : (0 : ℝ) < (n : ℝ))
    (ht_le_k : t ≤ k) (hkt_ge : (1 / 5) * (n : ℝ) ≤ (k : ℝ) - (t : ℝ))
    (hcl_inP : ∀ i : Fin t, cl (i, 0) ∈ P)
    (hcl_notP : ∀ (i : Fin t) (a : Fin 4), a ≠ 0 → cl (i, a) ∉ P)
    (hcl_adj : ∀ (i : Fin t) (a b : Fin 4), a ≠ b → H.Adj (cl (i, a)) (cl (i, b)))
    (hB_cov : (P.filter fun x => σ * (n : ℝ) < ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ)) ⊆
      (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0))
    (hB'_cov : (Pᶜ.filter fun y => σ * (n : ℝ) < ((P.filter fun x => ¬ H.Adj x y).card : ℝ)) ⊆
      (Finset.univ : Finset (Fin t)).image fun i => cl (i, 1))
    (I₁ P_off : Finset (Fin n))
    (hI₁_ind : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬ F.Adj u v)
    (hPoff_sub : P_off ⊆ P \ (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0))
    (e_gP : I₁ ≃ P_off)
    (hgP_good : ∀ u : I₁, (e_gP u).1 ∈ P)
    (S_all : Finset (Fin n))
    (hS_eq : S_all = (Finset.univ.filter fun v => v ∉ Set.range q) \ I₁)
    (g_Q : S_all ↪ Fin n)
    (hgQ_pool : ∀ v : S_all, g_Q v ∈ Pᶜ \ (((Finset.univ : Finset (Fin t)) ×ˢ ({1, 2, 3} : Finset (Fin 4))).image cl))
    (hgQ_adj : ∀ u v : S_all, F.Adj u.1 v.1 → H.Adj (g_Q u) (g_Q v))
    (hgQ_cross : ∀ (u : I₁) (v : S_all), F.Adj u.1 v.1 → H.Adj (e_gP u).1 (g_Q v))
    (hPrem_card : ((P \ (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0)) \ P_off).card = k - t)
    (U : Finset (Fin n))
    (hU_eq : U = (Pᶜ \ (((Finset.univ : Finset (Fin t)) ×ˢ ({1, 2, 3} : Finset (Fin 4))).image cl)) \ Finset.univ.image g_Q)
    (hU_card : U.card = 3 * (k - t))
    (tr_U : Fin (U.card / 3) × Fin 3 ↪ Fin U.card)
    (htrU_adj : ∀ (i : Fin (U.card / 3)) (a b : Fin 3), a ≠ b →
      H.Adj ((Finset.equivFin U).symm (tr_U (i, a))).1 ((Finset.equivFin U).symm (tr_U (i, b))).1) :
    ∃ (r : Fin k × Fin 4 ↪ Fin n) (J : Finset (Fin k)),
      (J.image (fun i => r (i, 0)) ⊆ P ∧
       (∀ i ∈ J, ∀ a : Fin 4, a ≠ 0 → r (i, a) ∉ P) ∧
       (∀ i a b, a ≠ b → (i ∉ J ∨ (a ≠ 0 ∧ b ≠ 0)) → H.Adj (r (i, a)) (r (i, b))) ∧
       (∀ i ∈ J, (J.image (fun i => r (i, 0))).card ≤
         2 * ((J.image (fun i => r (i, 0))).filter fun x => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))).card) ∧
       (∀ x ∈ J.image (fun i => r (i, 0)), J.card ≤
         2 * (J.filter fun i => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))).card)) ∧
      ∃ g : { v : Fin n // v ∉ Set.range q } ↪ { v : Fin n // v ∉ Set.range r },
        ∀ u v, F.Adj u.1 v.1 → H.Adj (g u).1 (g v).1 := by
  classical
  let C_P : Finset (Fin n) := (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0)
  let C_Q : Finset (Fin n) := ((Finset.univ : Finset (Fin t)) ×ˢ ({1, 2, 3} : Finset (Fin 4))).image cl
  let P_rem : Finset (Fin n) := (P \ C_P) \ P_off
  let Pool : Finset (Fin n) := Pᶜ \ C_Q
  let Q_off : Finset (Fin n) := Finset.univ.image g_Q
  let N : ℕ := U.card
  let eU : Fin N ≃ U := (Finset.equivFin U).symm
  have hU_sub_Pc : U ⊆ Pᶜ := by
    rw [hU_eq]; exact Finset.sdiff_subset.trans Finset.sdiff_subset
  have hN3_eq : N / 3 = k - t := by dsimp only [N]; omega
  let e_Prem : Fin (k - t) ≃ P_rem := (finCongr hPrem_card.symm).trans (Finset.equivFin P_rem).symm
  let rFun : Fin k × Fin 4 → Fin n := fun ⟨i, a⟩ =>
    if hi : i.1 < t then cl (⟨i.1, hi⟩, a)
    else if ha : a = 0 then (e_Prem ⟨i.1 - t, by omega⟩).1
    else (eU (tr_U (⟨i.1 - t, by omega⟩, ⟨a.1 - 1, by have := a.2; have : a.1 ≠ 0 := fun h => ha (Fin.ext h); omega⟩))).1
  have hr_inj : Function.Injective rFun := by
    have hPrem_in : ∀ j : Fin (k - t), (e_Prem j).1 ∈ P_rem := fun j => (e_Prem j).2
    have hU_in : ∀ p, (eU p).1 ∈ U := fun p => (eU p).2
    have hcl_not_Prem : ∀ (i : Fin t) (a : Fin 4), cl (i, a) ∉ P_rem := fun i a h => by
      have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1)
      fin_cases a
      · exact h1.2 (Finset.mem_image_of_mem (fun j => cl (j, 0)) (Finset.mem_univ i))
      · exact hcl_notP i 1 (by decide) h1.1
      · exact hcl_notP i 2 (by decide) h1.1
      · exact hcl_notP i 3 (by decide) h1.1
    have hcl_not_U : ∀ (i : Fin t) (a : Fin 4), cl (i, a) ∉ U := fun i a h => by
      rw [hU_eq] at h
      have h1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1
      fin_cases a
      · exact (Finset.mem_compl.mp h1.1) (hcl_inP i)
      · exact h1.2 (Finset.mem_image.mpr ⟨(i, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      · exact h1.2 (Finset.mem_image.mpr ⟨(i, 2), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      · exact h1.2 (Finset.mem_image.mpr ⟨(i, 3), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
    have hPrem_not_U : ∀ j : Fin (k - t), (e_Prem j).1 ∉ U := fun j h =>
      (Finset.mem_compl.mp (hU_sub_Pc h)) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (e_Prem j).2).1).1
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
    simp only [rFun] at h
    by_cases hi1 : i₁.1 < t <;> by_cases hi2 : i₂.1 < t
    · simp only [dif_pos hi1, dif_pos hi2] at h
      have heq := cl.injective h
      exact Prod.ext (Fin.ext (congrArg (fun p : Fin t × Fin 4 => p.1.1) heq))
        (congrArg (fun p : Fin t × Fin 4 => p.2) heq)
    · simp only [dif_pos hi1, dif_neg hi2] at h
      by_cases ha2 : a₂ = 0
      · simp only [dif_pos ha2] at h; exact (hcl_not_Prem _ _ (h ▸ hPrem_in _)).elim
      · simp only [dif_neg ha2] at h; exact (hcl_not_U _ _ (h ▸ hU_in _)).elim
    · simp only [dif_neg hi1, dif_pos hi2] at h
      by_cases ha1 : a₁ = 0
      · simp only [dif_pos ha1] at h; exact (hcl_not_Prem _ _ (h.symm ▸ hPrem_in _)).elim
      · simp only [dif_neg ha1] at h; exact (hcl_not_U _ _ (h.symm ▸ hU_in _)).elim
    · simp only [dif_neg hi1, dif_neg hi2] at h
      by_cases ha1 : a₁ = 0 <;> by_cases ha2 : a₂ = 0
      · simp only [dif_pos ha1, dif_pos ha2] at h
        subst ha1; subst ha2
        have heq := e_Prem.injective (Subtype.ext h)
        have hval : i₁.1 - t = i₂.1 - t := congrArg Fin.val heq
        have hi : i₁ = i₂ := Fin.ext (by omega)
        subst hi; rfl
      · simp only [dif_pos ha1, dif_neg ha2] at h
        exact (hPrem_not_U _ (h ▸ hU_in _)).elim
      · simp only [dif_neg ha1, dif_pos ha2] at h
        exact (hPrem_not_U _ (h.symm ▸ hU_in _)).elim
      · simp only [dif_neg hi1, dif_neg hi2, dif_neg ha1, dif_neg ha2] at h
        have heq := tr_U.injective (eU.injective (Subtype.ext h))
        have hval1 : i₁.1 - t = i₂.1 - t := congrArg (fun p : Fin (N / 3) × Fin 3 => p.1.1) heq
        have hval2 : a₁.1 - 1 = a₂.1 - 1 := congrArg (fun p : Fin (N / 3) × Fin 3 => p.2.1) heq
        have hi : i₁ = i₂ := Fin.ext (by omega)
        have ha : a₁ = a₂ := Fin.ext (by
          have h1 : a₁.1 ≠ 0 := fun h0 => ha1 (Fin.ext h0)
          have h2 : a₂.1 ≠ 0 := fun h0 => ha2 (Fin.ext h0)
          omega)
        exact Prod.ext hi ha
  let r : Fin k × Fin 4 ↪ Fin n := ⟨rFun, hr_inj⟩
  let J : Finset (Fin k) := Finset.univ.filter fun i : Fin k => t ≤ i.1
  have hJ_card : J.card = k - t := by
    have hbij : J.card = (Finset.univ : Finset (Fin (k - t))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1 - t, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hval : i₁.1 - t = i₂.1 - t := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j _
        have hj : j.1 < k - t := j.2
        exact ⟨⟨j.1 + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩
    simpa using hbij
  have hslots_eq : J.image (fun i => r (i, 0)) = P_rem := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hge : t ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hlt : ¬ i.1 < t := not_lt.mpr hge
      simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hlt, dite_true]
      exact (e_Prem _).2
    · intro hx
      let j := e_Prem.symm ⟨x, hx⟩
      have hj : j.1 < k - t := j.2
      refine Finset.mem_image.mpr ⟨⟨j.1 + t, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have hlt : ¬ j.1 + t < t := by omega
      simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hlt, dite_true]
      have hsub : (⟨j.1 + t - t, by omega⟩ : Fin (k - t)) = j := Fin.ext (by simp)
      rw [hsub]; simp [j]
  refine ⟨r, J, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- 1. slots r J ⊆ P
    rw [hslots_eq]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  · -- 2. ∀ i ∈ J, ∀ a ≠ 0, r (i, a) ∉ P
    intro i hi a ha
    have hlt : ¬ i.1 < t := not_lt.mpr (Finset.mem_filter.mp hi).2
    simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hlt, dif_neg ha]
    exact Finset.mem_compl.mp (hU_sub_Pc (eU _).2)
  · -- 3. edges of full cliques and triangles
    intro i a b hab hcond
    by_cases hi : i.1 < t
    · simp only [r, Function.Embedding.coeFn_mk, rFun, dif_pos hi]
      exact hcl_adj ⟨i.1, hi⟩ a b hab
    · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hi⟩
      obtain ⟨ha0, hb0⟩ := hcond.resolve_left (not_not.mpr hiJ)
      simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hi, dif_neg ha0, dif_neg hb0]
      have hab' : (⟨a.1 - 1, by have := a.2; have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h); omega⟩ : Fin 3) ≠
          ⟨b.1 - 1, by have := b.2; have : b.1 ≠ 0 := fun h => hb0 (Fin.ext h); omega⟩ := by
        intro heq
        have ha1 : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
        have hb1 : b.1 ≠ 0 := fun h => hb0 (Fin.ext h)
        have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val heq
        exact hab (Fin.ext (by omega))
      exact htrU_adj ⟨i.1 - t, by omega⟩ _ _ hab'
  · -- 4. ∀ i ∈ J, (slots r J).card ≤ 2 * ((slots r J).filter (Fits H r i)).card
    intro i hi
    rw [hslots_eq]
    have hlt : ¬ i.1 < t := not_lt.mpr (Finset.mem_filter.mp hi).2
    have hgood_y : ∀ a : Fin 4, a ≠ 0 → ((P.filter fun x => ¬ H.Adj x (r (i, a))).card : ℝ) ≤ σ * (n : ℝ) := by
      intro a ha
      have hyU : r (i, a) ∈ U := by
        simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hlt, dif_neg ha]
        exact (eU _).2
      have hy_not_img : r (i, a) ∉ Finset.univ.image (fun j : Fin t => cl (j, 1)) := fun himg => by
        rw [hU_eq] at hyU
        have hCQ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyU).1
        rcases Finset.mem_image.mp himg with ⟨j, -, hj⟩
        exact hCQ.2 (Finset.mem_image.mpr ⟨(j, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, hj⟩)
      have hyPc : r (i, a) ∈ Pᶜ := hU_sub_Pc hyU
      by_contra hgt; push Not at hgt
      exact hy_not_img (hB'_cov (Finset.mem_filter.mpr ⟨hyPc, hgt⟩))
    let Fail : Finset (Fin n) := P_rem.filter fun x => ¬ ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))
    have hFail_sub : Fail ⊆ ({1, 2, 3} : Finset (Fin 4)).biUnion fun a => P.filter fun x => ¬ H.Adj x (r (i, a)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      push Not at hx
      obtain ⟨a, ha0, hna⟩ := hx.2
      have ha123 : a ∈ ({1, 2, 3} : Finset (Fin 4)) := by
        fin_cases a <;> first | exact (ha0 rfl).elim | simp
      exact Finset.mem_biUnion.mpr ⟨a, ha123,
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx.1).1).1, hna⟩⟩
    have hFail_le : (Fail.card : ℝ) ≤ 3 * σ * (n : ℝ) := by
      have h1 : (Fail.card : ℝ) ≤ ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
          ((P.filter fun x => ¬ H.Adj x (r (i, a))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hFail_sub).trans Finset.card_biUnion_le
      have h2 : ∑ a ∈ ({1, 2, 3} : Finset (Fin 4)),
          ((P.filter fun x => ¬ H.Adj x (r (i, a))).card : ℝ) ≤
          ∑ _a ∈ ({1, 2, 3} : Finset (Fin 4)), σ * (n : ℝ) :=
        Finset.sum_le_sum fun a ha => hgood_y a (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> decide)
      have h3 : (∑ _a ∈ ({1, 2, 3} : Finset (Fin 4)), σ * (n : ℝ)) = 3 * σ * (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith only [h1, h2, h3]
    have hsplit : Fail.card + (P_rem.filter fun x => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))).card = P_rem.card := by
      have hsd : Fail = P_rem \ (P_rem.filter fun x => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))) := by
        ext x; simp only [Fail, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h2Fail : 2 * (Fail.card : ℝ) ≤ (P_rem.card : ℝ) := by
      rw [hPrem_card, Nat.cast_sub ht_le_k]; nlinarith only [hFail_le, hkt_ge, hσ_le, hn_pos]
    have h2Fail_nat : 2 * Fail.card ≤ P_rem.card := by exact_mod_cast h2Fail
    omega
  · -- 5. ∀ x ∈ slots r J, J.card ≤ 2 * (J.filter (fun i => Fits H r i x)).card
    intro x hx
    rw [hslots_eq] at hx
    have hx_good : ((Pᶜ.filter fun y => ¬ H.Adj x y).card : ℝ) ≤ σ * (n : ℝ) := by
      have hxP : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      have hx_notCP : x ∉ C_P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
      by_contra hgt; push Not at hgt
      exact hx_notCP (hB_cov (Finset.mem_filter.mpr ⟨hxP, hgt⟩))
    let FailJ : Finset (Fin k) := J.filter fun i => ¬ ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))
    have hFailJ_le : FailJ.card ≤ (Pᶜ.filter fun y => ¬ H.Adj x y).card := by
      have hex : ∀ i ∈ FailJ, ∃ a : Fin 4, a ≠ 0 ∧ ¬ H.Adj x (r (i, a)) := by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        push Not at h
        exact h
      let pick : Fin k → Fin n := fun i =>
        if h : i ∈ FailJ then r (i, (hex i h).choose) else x
      have hinj : Set.InjOn pick (FailJ : Set (Fin k)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : i₁ ∈ FailJ := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ FailJ := Finset.mem_coe.mp hi₂
        simp only [pick, dif_pos hi₁', dif_pos hi₂'] at heq
        exact congrArg Prod.fst (r.injective heq)
      have hsub : FailJ.image pick ⊆ Pᶜ.filter fun y => ¬ H.Adj x y := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        simp only [pick, dif_pos hi]
        have hspec := (hex i hi).choose_spec
        have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
        have hlt : ¬ i.1 < t := not_lt.mpr (Finset.mem_filter.mp hiJ).2
        have hyPc : r (i, (hex i hi).choose) ∈ Pᶜ := by
          have hrU : ∀ (a : Fin 4), a ≠ 0 → r (i, a) ∈ U := fun a ha => by
            simp only [r, Function.Embedding.coeFn_mk, rFun, dif_neg hlt, dif_neg ha]
            exact (eU _).2
          exact hU_sub_Pc (hrU _ hspec.1)
        exact Finset.mem_filter.mpr ⟨hyPc, hspec.2⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hsplit : FailJ.card + (J.filter fun i => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))).card = J.card := by
      have hsd : FailJ = J \ (J.filter fun i => ∀ a : Fin 4, a ≠ 0 → H.Adj x (r (i, a))) := by
        ext i; simp only [FailJ, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h2Fail : 2 * (FailJ.card : ℝ) ≤ (J.card : ℝ) := by
      rw [hJ_card, Nat.cast_sub ht_le_k]
      have h1 : (FailJ.card : ℝ) ≤ σ * (n : ℝ) := (Nat.cast_le.mpr hFailJ_le).trans hx_good
      nlinarith only [h1, hkt_ge, hσ_le, hn_pos]
    have h2Fail_nat : 2 * FailJ.card ≤ J.card := by exact_mod_cast h2Fail
    omega
  · -- Construct g : { v // v ∉ Set.range q } ↪ { v // v ∉ Set.range r }
    have hr_disj_Poff : ∀ y ∈ P_off, y ∉ Set.range r := by
      rintro y hy ⟨⟨i, a⟩, hEq⟩
      dsimp only [r, Function.Embedding.coeFn_mk, rFun] at hEq
      have hyP : y ∈ P := (Finset.mem_sdiff.mp (hPoff_sub hy)).1
      have hy_notCP : y ∉ C_P := (Finset.mem_sdiff.mp (hPoff_sub hy)).2
      split_ifs at hEq with hi ha
      · fin_cases a
        · exact hy_notCP (hEq ▸ Finset.mem_image_of_mem (fun j => cl (j, 0)) (Finset.mem_univ _))
        · exact hcl_notP _ 1 (by decide) (hEq ▸ hyP)
        · exact hcl_notP _ 2 (by decide) (hEq ▸ hyP)
        · exact hcl_notP _ 3 (by decide) (hEq ▸ hyP)
      · exact (Finset.mem_sdiff.mp (hEq ▸ (e_Prem _).2)).2 hy
      · exact (Finset.mem_compl.mp (hU_sub_Pc (hEq ▸ (eU _).2))) hyP
    have hr_disj_Qoff : ∀ y ∈ Q_off, y ∉ Set.range r := by
      rintro y hy ⟨⟨i, a⟩, hEq⟩
      dsimp only [r, Function.Embedding.coeFn_mk, rFun] at hEq
      have hyPool : y ∈ Pool := by
        rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩; exact hgQ_pool v
      have hyPc : y ∈ Pᶜ := (Finset.mem_sdiff.mp hyPool).1
      have hy_notCQ : y ∉ C_Q := (Finset.mem_sdiff.mp hyPool).2
      split_ifs at hEq with hi ha
      · fin_cases a
        · exact (Finset.mem_compl.mp hyPc) (hEq ▸ hcl_inP _)
        · exact hy_notCQ (hEq ▸ Finset.mem_image.mpr ⟨(_, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
        · exact hy_notCQ (hEq ▸ Finset.mem_image.mpr ⟨(_, 2), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
        · exact hy_notCQ (hEq ▸ Finset.mem_image.mpr ⟨(_, 3), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      · exact (Finset.mem_compl.mp hyPc) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hEq ▸ (e_Prem _).2)).1).1
      · have hyU : y ∈ U := hEq ▸ (eU _).2
        rw [hU_eq] at hyU
        exact (Finset.mem_sdiff.mp hyU).2 hy
    let gRaw : { v : Fin n // v ∉ Set.range q } → Fin n := fun u =>
      if hu : u.1 ∈ I₁ then (e_gP ⟨u.1, hu⟩).1
      else g_Q ⟨u.1, hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, hu⟩⟩
    have hgRaw_not_r : ∀ u : { v : Fin n // v ∉ Set.range q }, gRaw u ∉ Set.range r := fun u => by
      dsimp only [gRaw]
      split_ifs with hu
      · exact hr_disj_Poff _ (e_gP ⟨u.1, hu⟩).2
      · exact hr_disj_Qoff _ (Finset.mem_image_of_mem g_Q (Finset.mem_univ _))
    have hgRaw_inj : Function.Injective gRaw := by
      intro u₁ u₂ h
      dsimp only [gRaw] at h
      split_ifs at h with h1 h2 h2
      · have heq := e_gP.injective (Subtype.ext h)
        have hval : u₁.1 = u₂.1 := congrArg (fun w : I₁ => w.1) heq
        exact Subtype.ext hval
      · have hP1 : (e_gP ⟨u₁.1, h1⟩).1 ∈ P := hgP_good ⟨u₁.1, h1⟩
        have hPc2 : g_Q ⟨u₂.1, hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂.2⟩, h2⟩⟩ ∈ Pᶜ :=
          (Finset.mem_sdiff.mp (hgQ_pool _)).1
        exact ((Finset.mem_compl.mp hPc2) (h ▸ hP1)).elim
      · have hP2 : (e_gP ⟨u₂.1, h2⟩).1 ∈ P := hgP_good ⟨u₂.1, h2⟩
        have hPc1 : g_Q ⟨u₁.1, hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁.2⟩, h1⟩⟩ ∈ Pᶜ :=
          (Finset.mem_sdiff.mp (hgQ_pool _)).1
        exact ((Finset.mem_compl.mp hPc1) (h.symm ▸ hP2)).elim
      · have heq := g_Q.injective h
        have hval : u₁.1 = u₂.1 := congrArg (fun w : S_all => w.1) heq
        exact Subtype.ext hval
    refine ⟨⟨fun u => ⟨gRaw u, hgRaw_not_r u⟩, fun u₁ u₂ h => hgRaw_inj (congrArg Subtype.val h)⟩, ?_⟩
    intro u v huv
    change H.Adj (gRaw u) (gRaw v)
    dsimp only [gRaw]
    split_ifs with hu hv hv
    · exact (hI₁_ind u.1 hu v.1 hv huv).elim
    · exact hgQ_cross ⟨u.1, hu⟩ _ huv
    · exact (hgQ_cross ⟨v.1, hv⟩ _ huv.symm).symm
    · exact hgQ_adj _ _ huv

end BEC_H2

theorem OMA.solution :
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1.H2 := by
  classical
  open Finset SimpleGraph in
  intro ε₂ hε₂ hε₂le
  let σ : ℝ := ε₂ / 10000
  let η : ℝ := σ ^ 2
  have hσ0 : 0 < σ := by dsimp only [σ]; positivity
  have hσ_le : σ ≤ 1 / 80000 := by dsimp only [σ]; linarith only [hε₂le]
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ ε₂ := by
    dsimp only [η, σ]
    nlinarith only [hε₂, hε₂le]
  obtain ⟨N_tf, hTF⟩ := BEC_H2.exact_triangle_factor ε₂ hε₂ hε₂le
  let n₀ : ℕ := max (2 * N_tf + 10) (⌈2000 / ε₂⌉₊ + 10)
  refine ⟨η, hη0, hη_le, n₀, fun n hn F H _ _ c P hIn k q hq hmost => ?_⟩
  rcases hIn with ⟨hF3, -, -, hH, -, -, ⟨hP_card, hP_edges, -, hP_cut, hP_deg⟩, hQ, hmatch, hextend⟩
  have hn_2000 : 2000 / ε₂ ≤ (n : ℝ) := by
    have h1 : ⌈2000 / ε₂⌉₊ ≤ n := le_trans (Nat.le_add_right _ 10) ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_Ntf : 2 * N_tf + 10 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_2000
  have hn_16k : (16000 : ℝ) ≤ (n : ℝ) := by
    have h1 : (16000 : ℝ) ≤ 2000 / ε₂ := by rw [le_div_iff₀ hε₂]; linarith only [hε₂le]
    exact h1.trans hn_2000
  -- Step 1: Cover bad vertices B ∪ B' with t ≤ 2 * σ * n vertex-disjoint 4-cliques in H
  obtain ⟨t, cl, ht_le, hcl_inP, hcl_notP, hcl_adj, hB_cov, hB'_cov⟩ :=
    BEC_H2.bad_vertex_cliques H P hε₂ hε₂le rfl hn_2000 hH hP_card hP_edges hP_cut hmatch hextend
  let C_P : Finset (Fin n) := (Finset.univ : Finset (Fin t)).image fun i => cl (i, 0)
  let C_Q : Finset (Fin n) :=
    ((Finset.univ : Finset (Fin t)) ×ˢ ({1, 2, 3} : Finset (Fin 4))).image cl
  have hCP_sub : C_P ⊆ P := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact hcl_inP i
  have hCQ_sub : C_Q ⊆ Pᶜ := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨⟨i, a⟩, ha, rfl⟩
    rw [Finset.mem_product] at ha
    have ha0 : a ≠ 0 := by
      have := ha.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> decide
    exact Finset.mem_compl.mpr (hcl_notP i a ha0)
  have hCP_card : C_P.card = t := by
    rw [Finset.card_image_of_injective _ fun i₁ i₂ h => congrArg Prod.fst (cl.injective h)]; simp
  have hCQ_card : C_Q.card = 3 * t := by
    rw [Finset.card_image_of_injective _ cl.injective, Finset.card_product]
    simp [mul_comm]
  -- Step 2: Split V_off = {v | v ∉ Set.range q} into I₁ (size P.card - k) + 2-degenerate S_all
  let V_off : Finset (Fin n) := Finset.univ.filter fun v => v ∉ Set.range q
  have h4k_le_n : 4 * k ≤ n := by
    have hcard : (Finset.univ.image q).card = 4 * k := by
      rw [Finset.card_image_of_injective _ q.injective]; simp [mul_comm]
    exact hcard ▸ (Finset.card_le_univ _).trans (by simp)
  have hVoff_card : V_off.card + 4 * k = n := by
    have hcomp : V_off = Finset.univ \ Finset.univ.image q := by
      ext v; simp [V_off, Set.mem_range]
    rw [hcomp]
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image q))
    rw [Finset.card_image_of_injective _ q.injective] at h1
    simpa [mul_comm] using h1
  have hmost' : (n : ℝ) ≤ 4 * (k : ℝ) + (ε₂ / 100) * (n : ℝ) := hmost
  have hVoff_le : (V_off.card : ℝ) ≤ (ε₂ / 100) * (n : ℝ) := by
    have h1 : (V_off.card : ℝ) + 4 * (k : ℝ) = (n : ℝ) := by exact_mod_cast hVoff_card
    linarith only [h1, hmost']
  have hk_le_P : k ≤ P.card := by omega
  have hd_P_eq : (V_off.card + 3) / 4 = P.card - k := by omega
  obtain ⟨I₁, hI₁_sub, hI₁_card, hI₁_ind, hS_deg⟩ :=
    BEC_H2.split_two_degenerate F (le_of_eq hF3) V_off
  rw [hd_P_eq] at hI₁_card
  let S_all : Finset (Fin n) := V_off \ I₁
  have ht_le_k : t ≤ k := by
    have hk_lo : (1 / 4 - ε₂ / 400) * (n : ℝ) ≤ (k : ℝ) := by linarith only [hmost']
    have hlt : (t : ℝ) ≤ (k : ℝ) := by nlinarith only [ht_le, hk_lo, hσ_le, hε₂le, hn_pos]
    exact_mod_cast hlt
  -- Embed I₁ into P \ C_P (all good vertices)
  have hI₁_le_P_rem : I₁.card ≤ (P \ C_P).card := by
    have := Finset.card_sdiff_add_card_eq_card hCP_sub
    omega
  obtain ⟨P_off, hPoff_sub, hPoff_card⟩ := Finset.exists_subset_card_eq hI₁_le_P_rem
  let e_gP : I₁ ≃ P_off := (Finset.equivFin I₁).trans ((finCongr (hPoff_card.symm)).trans (Finset.equivFin P_off).symm)
  let g_P : I₁ → Fin n := fun u => (e_gP u).1
  have hgP_good : ∀ u : I₁, g_P u ∈ P ∧ ((Pᶜ.filter fun y => ¬ H.Adj (g_P u) y).card : ℝ) ≤ σ * (n : ℝ) := by
    intro u
    have hmem := hPoff_sub (e_gP u).2
    rw [Finset.mem_sdiff] at hmem
    refine ⟨hmem.1, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hmem.2 (hB_cov (Finset.mem_filter.mpr ⟨hmem.1, hgt⟩))
  -- Embed S_all into Pool = Pᶜ \ C_Q via 2-degenerate greedy embedding
  let Pool : Finset (Fin n) := Pᶜ \ C_Q
  have hPool_card_eq : Pool.card + 3 * t = n - P.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hCQ_sub
    rw [hCQ_card, Finset.card_compl, Fintype.card_fin] at h1
    exact h1
  have hPool_card_lo : (n - P.card : ℝ) - 6 * σ * (n : ℝ) ≤ (Pool.card : ℝ) := by
    have hPn : P.card ≤ n := (Finset.card_le_univ P).trans (by simp)
    have h1 : (Pool.card : ℝ) + 3 * (t : ℝ) = (n : ℝ) - (P.card : ℝ) := by
      have hcast : ((n - P.card : ℕ) : ℝ) = (n : ℝ) - (P.card : ℝ) := Nat.cast_sub hPn
      have hnatR : (Pool.card : ℝ) + 3 * (t : ℝ) = ((n - P.card : ℕ) : ℝ) := by exact_mod_cast hPool_card_eq
      linarith only [hnatR, hcast]
    dsimp only [σ]
    linarith only [h1, ht_le]
  have hS_card_le : (S_all.card : ℝ) ≤ (ε₂ / 100) * (n : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hVoff_le
  obtain ⟨g_Q, hgQ_pool, hgQ_adj, hgQ_cross⟩ :=
    BEC_H2.embed_two_degenerate_into_pool F H P Pool I₁ S_all hε₂ hε₂le rfl hn_2000
      (le_of_eq hF3) hP_card hP_deg Finset.sdiff_subset hPool_card_lo hS_card_le
      Finset.disjoint_sdiff hS_deg g_P hgP_good S_all Subset.rfl
  -- Step 3: Exact triangle factor on remaining U = Pool \ image g_Q (size 3 * (k - t))
  let P_rem : Finset (Fin n) := (P \ C_P) \ P_off
  let Q_off : Finset (Fin n) := Finset.univ.image g_Q
  let U : Finset (Fin n) := Pool \ Q_off
  have hPrem_card : P_rem.card = k - t := by
    have h1 := Finset.card_sdiff_add_card_eq_card hCP_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hPoff_sub
    dsimp only [P_rem]
    rw [hCP_card] at h1
    rw [hPoff_card, hI₁_card] at h2
    omega
  have hQoff_sub : Q_off ⊆ Pool := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨v, -, rfl⟩; exact hgQ_pool v
  have hQoff_card : Q_off.card = S_all.card := by
    rw [Finset.card_image_of_injective _ g_Q.injective]; simp
  have hSall_card : S_all.card + I₁.card = V_off.card := Finset.card_sdiff_add_card_eq_card hI₁_sub
  have hU_card : U.card = 3 * (k - t) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hQoff_sub
    dsimp only [U]
    rw [hQoff_card] at h1
    omega
  let N : ℕ := U.card
  have hU_sub_Pc : U ⊆ Pᶜ := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hPc_sdiff_U_card : (Pᶜ \ U).card = 3 * t + S_all.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU_sub_Pc
    rw [Finset.card_compl, Fintype.card_fin] at h1
    omega
  have hPc_sdiff_U_le : ((Pᶜ \ U).card : ℝ) ≤ (81 / 10000) * ε₂ * (n : ℝ) := by
    have hSall_le : 4 * S_all.card ≤ 3 * V_off.card := by omega
    have hSallR : (S_all.card : ℝ) ≤ (3 / 400) * ε₂ * (n : ℝ) := by
      have h1 : 4 * (S_all.card : ℝ) ≤ 3 * (V_off.card : ℝ) := by exact_mod_cast hSall_le
      linarith only [h1, hVoff_le]
    have h1 : ((Pᶜ \ U).card : ℝ) = 3 * (t : ℝ) + (S_all.card : ℝ) := by exact_mod_cast hPc_sdiff_U_card
    have h6σ : 6 * σ * (n : ℝ) = (6 / 10000) * ε₂ * (n : ℝ) := by dsimp only [σ]; ring
    linarith only [h1, ht_le, hSallR, h6σ]
  have hN_lo : (0.74 : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
    have h1 : (U.card : ℝ) + ((Pᶜ \ U).card : ℝ) = (n : ℝ) - (P.card : ℝ) := by
      have hPn : P.card ≤ n := (Finset.card_le_univ P).trans (by simp)
      have hsd := Finset.card_sdiff_add_card_eq_card hU_sub_Pc
      rw [Finset.card_compl, Fintype.card_fin] at hsd
      have hcast : ((n - P.card : ℕ) : ℝ) = (n : ℝ) - (P.card : ℝ) := Nat.cast_sub hPn
      have hnatR : ((Pᶜ \ U).card : ℝ) + (U.card : ℝ) = ((n - P.card : ℕ) : ℝ) := by exact_mod_cast hsd
      linarith only [hnatR, hcast]
    have hP_hi : (P.card : ℝ) ≤ (n : ℝ) / 4 + 1 := by
      have : 4 * P.card ≤ n + 3 := by omega
      have : 4 * (P.card : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast this
      linarith only [this]
    nlinarith only [h1, hPc_sdiff_U_le, hP_hi, hε₂le, hn_16k]
  have hN_ge_Ntf : N_tf ≤ N := by
    have h1 : (N_tf : ℝ) ≤ (N : ℝ) := by
      have h2 : 2 * (N_tf : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * N_tf ≤ n by omega)
      linarith only [hN_lo, h2, hn_pos]
    exact_mod_cast h1
  have h3N : 3 ∣ N := ⟨k - t, hU_card⟩
  let eU : Fin N ≃ U := (Finset.equivFin U).symm
  let G_U : SimpleGraph (Fin N) :=
    { Adj := fun u v => H.Adj (eU u).1 (eU v).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGU_deg : ∀ v : Fin N, (2 / 3 - ε₂ / 200) * (N : ℝ) ≤ ((G_U.neighborFinset v).card : ℝ) := by
    intro v
    have hv_notP : (eU v).1 ∉ P := Finset.mem_compl.mp (hU_sub_Pc (eU v).2)
    have hdv := hP_deg (eU v).1 hv_notP
    have hdrop : (H.neighborFinset (eU v).1 \ P).card ≤ (G_U.neighborFinset v).card + (Pᶜ \ U).card := by
      have hsub : H.neighborFinset (eU v).1 \ P ⊆
          ((G_U.neighborFinset v).image fun w => (eU w).1) ∪ (Pᶜ \ U) := by
        intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
        by_cases hwU : w ∈ U
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨eU.symm ⟨w, hwU⟩, ?_, by simp⟩)
          rw [SimpleGraph.mem_neighborFinset]; simpa [G_U] using hw.1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hw.2, hwU⟩)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
    have hPc_eq : n - P.card = N + (Pᶜ \ U).card := by
      have hsd := Finset.card_sdiff_add_card_eq_card hU_sub_Pc
      rw [Finset.card_compl, Fintype.card_fin] at hsd
      omega
    have h3deg : 2 * N ≤ 3 * (G_U.neighborFinset v).card + (Pᶜ \ U).card + 1 := by omega
    have h3degR : 2 * (N : ℝ) ≤ 3 * ((G_U.neighborFinset v).card : ℝ) + ((Pᶜ \ U).card : ℝ) + 1 := by
      exact_mod_cast h3deg
    have h1_small : (1 : ℝ) ≤ (1 / 2000) * ε₂ * (n : ℝ) := by
      have h1 : 2000 ≤ (n : ℝ) * ε₂ := (div_le_iff₀ hε₂).mp hn_2000
      linarith only [h1]
    have hN_eps : (111 / 10000) * ε₂ * (n : ℝ) ≤ (3 * ε₂ / 200) * (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hN_lo (by positivity : 0 ≤ 3 * ε₂ / 200)
      linarith only [h1]
    linarith only [h3degR, hPc_sdiff_U_le, h1_small, hN_eps]
  have hGU_nonsparse : ∀ Q' : Finset (Fin N), (1 / 3 - (3 / 5) * ε₂) * (N : ℝ) ≤ (Q'.card : ℝ) →
      ε₂ * (N : ℝ) ^ 2 < ((G_U.interedges Q' Q').card : ℝ) := by
    intro Q' hQ'
    let Q : Finset (Fin n) := Q'.image fun u => (eU u).1
    have hQ_card : Q.card = Q'.card :=
      Finset.card_image_of_injective _ fun u v h => eU.injective (Subtype.ext h)
    have hQ_disj : Disjoint P Q :=
      Finset.disjoint_left.mpr fun x hxP hxQ => by
        rcases Finset.mem_image.mp hxQ with ⟨u, -, rfl⟩
        exact (Finset.mem_compl.mp (hU_sub_Pc (eU u).2)) hxP
    have hQ_ge : (1 / 4 - ε₂) * (n : ℝ) ≤ (Q.card : ℝ) := by
      rw [hQ_card]
      have hN_lo2 : (3 / 4 - ε₂ / 100) * (n : ℝ) - 1 ≤ (N : ℝ) := by
        have h1 : (U.card : ℝ) + ((Pᶜ \ U).card : ℝ) = (n : ℝ) - (P.card : ℝ) := by
          have hPn : P.card ≤ n := (Finset.card_le_univ P).trans (by simp)
          have hsd := Finset.card_sdiff_add_card_eq_card hU_sub_Pc
          rw [Finset.card_compl, Fintype.card_fin] at hsd
          have hcast : ((n - P.card : ℕ) : ℝ) = (n : ℝ) - (P.card : ℝ) := Nat.cast_sub hPn
          have hnatR : ((Pᶜ \ U).card : ℝ) + (U.card : ℝ) = ((n - P.card : ℕ) : ℝ) := by exact_mod_cast hsd
          linarith only [hnatR, hcast]
        have hP_hi : (P.card : ℝ) ≤ (n : ℝ) / 4 + 1 := by
          have : 4 * P.card ≤ n + 3 := by omega
          have : 4 * (P.card : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast this
          linarith only [this]
        have hεn : 0 ≤ ε₂ * (n : ℝ) := by positivity
        linarith only [h1, hPc_sdiff_U_le, hP_hi, hεn]
      have h1_small : (1 : ℝ) ≤ (1 / 2000) * ε₂ * (n : ℝ) := by
        have h1 : 2000 ≤ (n : ℝ) * ε₂ := (div_le_iff₀ hε₂).mp hn_2000
        linarith only [h1]
      have hN_lo3 : (3 / 4 - ε₂ / 50) * (n : ℝ) ≤ (N : ℝ) := by linarith only [hN_lo2, h1_small]
      have hcoef : (1 / 4 - ε₂) ≤ (1 / 3 - (3 / 5) * ε₂) * (3 / 4 - ε₂ / 50) := by
        nlinarith only [hε₂, hε₂le]
      have hstep1 := mul_le_mul_of_nonneg_right hcoef hn_pos.le
      have hstep2 := mul_le_mul_of_nonneg_left hN_lo3 (by linarith only [hε₂le] : 0 ≤ 1 / 3 - (3 / 5) * ε₂)
      linarith only [hQ', hstep1, hstep2]
    have hnotsp := hQ Q hQ_disj
    have hQ_edges : ε₂ * (n : ℝ) ^ 2 < ((H.interedges Q Q).card : ℝ) := by
      by_contra hle; push Not at hle; exact hnotsp ⟨hQ_ge, hle⟩
    have hcard_eq : (G_U.interedges Q' Q').card = (H.interedges Q Q).card := by
      refine Finset.card_bij (fun p _ => ((eU p.1).1, (eU p.2).1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rw [SimpleGraph.mk_mem_interedges_iff] at hp ⊢
        exact ⟨Finset.mem_image_of_mem _ hp.1, Finset.mem_image_of_mem _ hp.2.1, hp.2.2⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        exact Prod.ext (eU.injective (Subtype.ext (congrArg Prod.fst h)))
          (eU.injective (Subtype.ext (congrArg Prod.snd h)))
      · intro ⟨x, y⟩ hp
        rw [SimpleGraph.mk_mem_interedges_iff] at hp
        rcases Finset.mem_image.mp hp.1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hp.2.1 with ⟨v, hv, rfl⟩
        exact ⟨(u, v), G_U.mk_mem_interedges_iff.mpr ⟨hu, hv, hp.2.2⟩, rfl⟩
    rw [hcard_eq]
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ U).trans (by simp)
    have hsq : ε₂ * (N : ℝ) ^ 2 ≤ ε₂ * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_n 2) hε₂.le
    linarith only [hQ_edges, hsq]
  obtain ⟨tr_U, htrU_adj⟩ := hTF N hN_ge_Ntf h3N G_U hGU_deg hGU_nonsparse
  -- Step 4: Assemble r, J, CliqueScaffold, and g via build_scaffold_data
  have hkt_ge : (1 / 5) * (n : ℝ) ≤ (k : ℝ) - (t : ℝ) := by
    have hk_lo : (1 / 4 - ε₂ / 400) * (n : ℝ) ≤ (k : ℝ) := by linarith only [hmost']
    nlinarith only [hk_lo, ht_le, hσ_le, hε₂le, hn_pos]
  obtain ⟨r, J, ⟨hs1, hs2, hs3, hs4, hs5⟩, ⟨g, hg⟩⟩ :=
    BEC_H2.build_scaffold_data F H P q cl hσ_le hn_pos ht_le_k hkt_ge
      hcl_inP hcl_notP hcl_adj hB_cov hB'_cov I₁ P_off hI₁_ind hPoff_sub e_gP
      (fun u => (hgP_good u).1) S_all rfl g_Q hgQ_pool hgQ_adj hgQ_cross
      hPrem_card U rfl hU_card tr_U htrU_adj
  refine ⟨r, J, ⟨hs1, hs2, hs3, ?_, ?_⟩, g, hg⟩
  · intro i hi
    refine (hs4 i hi).trans (Nat.mul_le_mul_left 2 (le_of_eq ?_))
    congr 1; ext x; simp only [Finset.mem_filter]; rfl
  · intro x hx
    refine (hs5 x hx).trans (Nat.mul_le_mul_left 2 (le_of_eq ?_))
    congr 1; ext i; simp only [Finset.mem_filter]; rfl
