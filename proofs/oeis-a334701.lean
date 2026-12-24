import OMAStatements.S_oeis_a334701
import Mathlib

open OMA.S_oeis_a334701

namespace OMA.P_oeis_a334701

/-! ### Section 1: Segments and Affine Lines in `ℝ × ℝ` -/

lemma mem_segment_came_iff {m k : ℕ} {p : ℝ × ℝ} (hy0 : 0 < p.2) (hy1 : p.2 < 1) :
    p ∈ segment ℝ ((m : ℝ), (0 : ℝ)) ((k : ℝ), (1 : ℝ)) ↔
      (1 - p.2) * (m : ℝ) + p.2 * (k : ℝ) = p.1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨_, _⟩, ht⟩
    have h1 := congr_arg Prod.fst ht
    have h2 := congr_arg Prod.snd ht
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at h1 h2
    subst h2
    exact h1
  · intro h
    refine ⟨p.2, ⟨le_of_lt hy0, le_of_lt hy1⟩, ?_⟩
    apply Prod.ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      exact h
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]

lemma cameSegment_injective {m₁ k₁ m₂ k₂ : ℕ}
    (h : segment ℝ ((m₁ : ℝ), (0 : ℝ)) ((k₁ : ℝ), (1 : ℝ)) =
         segment ℝ ((m₂ : ℝ), (0 : ℝ)) ((k₂ : ℝ), (1 : ℝ))) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  have hm : ((m₁ : ℝ), (0 : ℝ)) ∈ segment ℝ ((m₂ : ℝ), (0 : ℝ)) ((k₂ : ℝ), (1 : ℝ)) := by
    rw [← h]
    exact left_mem_segment ℝ _ _
  have hk : ((k₁ : ℝ), (1 : ℝ)) ∈ segment ℝ ((m₂ : ℝ), (0 : ℝ)) ((k₂ : ℝ), (1 : ℝ)) := by
    rw [← h]
    exact right_mem_segment ℝ _ _
  rw [segment_eq_image] at hm hk
  rcases hm with ⟨t, _, ht⟩
  rcases hk with ⟨s, _, hs⟩
  have ht1 := congr_arg Prod.fst ht
  have ht2 := congr_arg Prod.snd ht
  have hs1 := congr_arg Prod.fst hs
  have hs2 := congr_arg Prod.snd hs
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at ht1 ht2 hs1 hs2
  subst ht2
  subst hs2
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at ht1 hs1
  exact ⟨Nat.cast_injective ht1.symm, Nat.cast_injective hs1.symm⟩

lemma mem_affineSpan_pair_iff {p q r : ℝ × ℝ} (hpq : p ≠ q) :
    r ∈ (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) ↔
      (r.1 - p.1) * (q.2 - p.2) = (r.2 - p.2) * (q.1 - p.1) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congr_arg Prod.fst ht
    have h2 := congr_arg Prod.snd ht
    simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [← h1, ← h2]
    ring
  · intro h
    by_cases hx : q.1 - p.1 = 0
    · have hy : q.2 - p.2 ≠ 0 := by
        intro hy
        apply hpq
        exact Prod.ext (by linarith) (by linarith)
      refine ⟨(r.2 - p.2) / (q.2 - p.2), ?_⟩
      have hr1 : r.1 = p.1 := by
        have h' : (r.1 - p.1) * (q.2 - p.2) = 0 := by rw [h, hx, mul_zero]
        rcases mul_eq_zero.mp h' with h1 | h2
        · linarith
        · exact absurd h2 hy
      apply Prod.ext
      · simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hq1 : q.1 = p.1 := by linarith
        rw [hq1, hr1]
        ring
      · simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hy]
        ring
    · refine ⟨(r.1 - p.1) / (q.1 - p.1), ?_⟩
      apply Prod.ext
      · simp only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hx]
        ring
      · simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have h' : (r.2 - p.2) * (q.1 - p.1) = (r.1 - p.1) * (q.2 - p.2) := h.symm
        field_simp [hx]
        linarith

lemma affineSpan_eq_linear_eq {p q : ℝ × ℝ} {c₁ c₂ d : ℝ} (hpq : p ≠ q)
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hp : c₁ * p.1 + c₂ * p.2 = d) (hq : c₁ * q.1 + c₂ * q.2 = d) :
    (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      {u : ℝ × ℝ | c₁ * u.1 + c₂ * u.2 = d} := by
  ext u
  rw [mem_affineSpan_pair_iff hpq, Set.mem_ofPred_eq]
  have hd : c₁ * (q.1 - p.1) + c₂ * (q.2 - p.2) = 0 := by linarith
  constructor
  · intro hu
    rcases hc with hc1 | hc2
    · by_cases hqx : q.1 - p.1 = 0
      · have hqy : q.2 - p.2 ≠ 0 := fun h => hpq (Prod.ext (by linarith) (by linarith))
        have hc2' : c₂ = 0 := by
          have : c₂ * (q.2 - p.2) = 0 := by linear_combination hd - c₁ * hqx
          exact (mul_eq_zero.mp this).resolve_right hqy
        have hu1 : u.1 = p.1 := by
          have : (u.1 - p.1) * (q.2 - p.2) = 0 := by rw [hu, hqx, mul_zero]
          linarith [(mul_eq_zero.mp this).resolve_right hqy]
        rw [hc2'] at hp ⊢
        rw [hu1]; linarith
      · apply mul_left_cancel₀ hqx
        linear_combination -c₂ * hu + (u.1 - p.1) * hd + (q.1 - p.1) * hp
    · by_cases hqy : q.2 - p.2 = 0
      · have hqx : q.1 - p.1 ≠ 0 := fun h => hpq (Prod.ext (by linarith) (by linarith))
        have hc1' : c₁ = 0 := by
          have : c₁ * (q.1 - p.1) = 0 := by linear_combination hd - c₂ * hqy
          exact (mul_eq_zero.mp this).resolve_right hqx
        have hu2 : u.2 = p.2 := by
          have : (u.2 - p.2) * (q.1 - p.1) = 0 := by rw [← hu, hqy, mul_zero]
          linarith [(mul_eq_zero.mp this).resolve_right hqx]
        rw [hc1'] at hp ⊢
        rw [hu2]; linarith
      · apply mul_left_cancel₀ hqy
        linear_combination c₁ * hu + (u.2 - p.2) * hd + (q.2 - p.2) * hp
  · intro hu
    have hu' : c₁ * (u.1 - p.1) + c₂ * (u.2 - p.2) = 0 := by linarith
    rcases hc with hc1 | hc2
    · apply mul_left_cancel₀ hc1
      linear_combination (q.2 - p.2) * hu' - (u.2 - p.2) * hd
    · apply mul_left_cancel₀ hc2
      linear_combination -(q.1 - p.1) * hu' + (u.1 - p.1) * hd

lemma affineSpan_pair_eq_of_mem {p q a b : ℝ × ℝ} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))
    (hb : b ∈ (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) :
    (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) =
    (affineSpan ℝ ({a, b} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  set c₁ : ℝ := q.2 - p.2
  set c₂ : ℝ := p.1 - q.1
  set d : ℝ := c₁ * p.1 + c₂ * p.2
  have hc : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (by linarith) (by linarith))
  have hp : c₁ * p.1 + c₂ * p.2 = d := rfl
  have hq : c₁ * q.1 + c₂ * q.2 = d := by dsimp [c₁, c₂, d]; ring
  have hLpq := affineSpan_eq_linear_eq hpq hc hp hq
  have ha' : c₁ * a.1 + c₂ * a.2 = d := by rwa [hLpq] at ha
  have hb' : c₁ * b.1 + c₂ * b.2 = d := by rwa [hLpq] at hb
  rw [hLpq, affineSpan_eq_linear_eq hab hc ha' hb']

lemma line_eq_affineSpan_of_mem {L : Set (ℝ × ℝ)} (hL : IsLine L) {a b : ℝ × ℝ}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    L = (affineSpan ℝ ({a, b} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  rcases hL with ⟨p, q, hpq, rfl⟩
  exact affineSpan_pair_eq_of_mem hpq hab ha hb

/-! ### Section 2: Duality and Zabolotskii's Identity -/

/-- Lines through exactly two points of `{0, ..., n}²` with strictly negative slope. -/
def negLines2 (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  {L | IsLine L ∧ (L ∩ gridPoints (n + 1)).ncard = 2 ∧
       ∀ p ∈ L, ∀ q ∈ L, p ≠ q → (p.1 - q.1) * (p.2 - q.2) < 0}

/-- Lines through exactly two points of `{0, ..., n}²` with strictly positive slope. -/
def posLines2 (n : ℕ) : Set (Set (ℝ × ℝ)) :=
  {L | IsLine L ∧ (L ∩ gridPoints (n + 1)).ncard = 2 ∧
       ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 0 < (p.1 - q.1) * (p.2 - q.2)}

lemma finite_gridPoints (m : ℕ) : (gridPoints m).Finite := by
  have hsub : gridPoints m ⊆
      (fun p : ℕ × ℕ => ((p.1 : ℝ), (p.2 : ℝ))) '' ((Finset.range m ×ˢ Finset.range m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro p ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), by simp [hx, hy], rfl⟩
  exact ((Finset.range m ×ˢ Finset.range m).finite_toSet.image _).subset hsub

lemma finite_figureSegments (n : ℕ) : (figureSegments n).Finite := by
  have hsub : figureSegments n ⊆
      (fun p : ℕ × ℕ => segment ℝ ((p.1 : ℝ), (0 : ℝ)) ((p.2 : ℝ), (1 : ℝ))) ''
        ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro s ⟨m, hm, k, hk, rfl⟩
    exact ⟨(m, k), by simp [Nat.lt_succ_of_le hm, Nat.lt_succ_of_le hk], rfl⟩
  exact ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet.image _).subset hsub

lemma exists_pair_of_ncard_eq_two {α : Type*} {s : Set α} (h : s.ncard = 2) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  rcases Set.ncard_eq_two.mp h with ⟨a, b, hab, rfl⟩
  exact ⟨a, Set.mem_insert a {b}, b, Set.mem_insert_of_mem a (Set.mem_singleton b), hab⟩

lemma finite_lines2 (m : ℕ) :
    ({L : Set (ℝ × ℝ) | IsLine L ∧ (L ∩ gridPoints m).ncard = 2}).Finite := by
  have hsub : {L : Set (ℝ × ℝ) | IsLine L ∧ (L ∩ gridPoints m).ncard = 2} ⊆
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (affineSpan ℝ ({pq.1, pq.2} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) ''
        (gridPoints m ×ˢ gridPoints m) := by
    rintro L ⟨hL, hcard⟩
    rcases exists_pair_of_ncard_eq_two hcard with ⟨a, ⟨haL, haG⟩, b, ⟨hbL, hbG⟩, hab⟩
    exact ⟨(a, b), ⟨haG, hbG⟩, (line_eq_affineSpan_of_mem hL haL hbL hab).symm⟩
  exact (((finite_gridPoints m).prod (finite_gridPoints m)).image _).subset hsub

/-- The dual line `{(u, v) | (1 - y) u + y v = x}` of an interior point `p = (x, y)`. -/
def dualLine (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | (1 - p.2) * u.1 + p.2 * u.2 = p.1}

lemma dualLine_inter_grid_ncard_eq {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ stripInterior n) :
    (dualLine p ∩ gridPoints (n + 1)).ncard = ({s ∈ figureSegments n | p ∈ s}).ncard := by
  rcases hp with ⟨_, _, hy0, hy1⟩
  refine Set.ncard_congr
    (fun u _ => segment ℝ (u.1, (0 : ℝ)) (u.2, (1 : ℝ)))
    ?_ ?_ ?_
  · rintro u ⟨huL, ⟨m, hm, k, hk, rfl⟩⟩
    have hm' : m ≤ n := Nat.lt_succ_iff.mp hm
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    refine ⟨⟨m, hm', k, hk', rfl⟩, ?_⟩
    rw [mem_segment_came_iff hy0 hy1]
    exact huL
  · rintro u₁ u₂ ⟨_, ⟨m₁, _, k₁, _, rfl⟩⟩ ⟨_, ⟨m₂, _, k₂, _, rfl⟩⟩ heq
    rcases cameSegment_injective heq with ⟨rfl, rfl⟩
    rfl
  · rintro s ⟨⟨m, hm, k, hk, rfl⟩, hps⟩
    refine ⟨((m : ℝ), (k : ℝ)), ⟨?_, m, Nat.lt_succ_of_le hm, k, Nat.lt_succ_of_le hk, rfl⟩, rfl⟩
    exact (mem_segment_came_iff hy0 hy1).mp hps

lemma a334701_eq_negLines2_ncard (n : ℕ) : a334701 n = (negLines2 n).ncard := by
  unfold a334701
  refine Set.ncard_congr (fun p _ => dualLine p) ?_ ?_ ?_
  · rintro p ⟨hpI, hpC⟩
    have hcard : (dualLine p ∩ gridPoints (n + 1)).ncard = 2 := by
      rw [dualLine_inter_grid_ncard_eq hpI, hpC]
    rcases exists_pair_of_ncard_eq_two hcard with ⟨a, ⟨haL, _⟩, b, ⟨hbL, _⟩, hab⟩
    rcases hpI with ⟨_, _, hy0, hy1⟩
    have hL : IsLine (dualLine p) := by
      refine ⟨a, b, hab, ?_⟩
      exact (affineSpan_eq_linear_eq hab (Or.inr (ne_of_gt hy0)) haL hbL).symm
    refine ⟨hL, hcard, ?_⟩
    intro u hu v hv huv
    have hsub : (1 - p.2) * (u.1 - v.1) + p.2 * (u.2 - v.2) = 0 := by
      change (1 - p.2) * u.1 + p.2 * u.2 = p.1 at hu
      change (1 - p.2) * v.1 + p.2 * v.2 = p.1 at hv
      linarith
    have h1y : 0 < 1 - p.2 := by linarith
    have hvne : u.2 ≠ v.2 := by
      intro heq
      have h1 : u.1 - v.1 = 0 := by nlinarith
      exact huv (Prod.ext (by linarith) heq)
    have hsq : 0 < (u.2 - v.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hvne)
    have hmul : (1 - p.2) * ((u.1 - v.1) * (u.2 - v.2)) = -p.2 * (u.2 - v.2) ^ 2 := by
      linear_combination (u.2 - v.2) * hsub
    nlinarith
  · rintro p₁ p₂ ⟨hp₁I, hp₁C⟩ ⟨hp₂I, _⟩ heq
    have hcard : (dualLine p₁ ∩ gridPoints (n + 1)).ncard = 2 := by
      rw [dualLine_inter_grid_ncard_eq hp₁I, hp₁C]
    rcases exists_pair_of_ncard_eq_two hcard with ⟨a, ⟨ha1, _⟩, b, ⟨hb1, _⟩, hab⟩
    have ha2 : a ∈ dualLine p₂ := heq ▸ ha1
    have hb2 : b ∈ dualLine p₂ := heq ▸ hb1
    change (1 - p₁.2) * a.1 + p₁.2 * a.2 = p₁.1 at ha1
    change (1 - p₁.2) * b.1 + p₁.2 * b.2 = p₁.1 at hb1
    change (1 - p₂.2) * a.1 + p₂.2 * a.2 = p₂.1 at ha2
    change (1 - p₂.2) * b.1 + p₂.2 * b.2 = p₂.1 at hb2
    have h1 : (1 - p₁.2) * (a.1 - b.1) + p₁.2 * (a.2 - b.2) = 0 := by linarith
    have h2 : (1 - p₂.2) * (a.1 - b.1) + p₂.2 * (a.2 - b.2) = 0 := by linarith
    have hdiff : (p₁.2 - p₂.2) * ((a.2 - b.2) - (a.1 - b.1)) = 0 := by linarith
    rcases hp₁I with ⟨_, _, hy10, hy11⟩
    have hne : (a.2 - b.2) - (a.1 - b.1) ≠ 0 := by
      intro hzero
      have hab1 : a.1 - b.1 = a.2 - b.2 := by linarith
      have : a.1 - b.1 = 0 := by nlinarith
      exact hab (Prod.ext (by linarith) (by linarith))
    have hy : p₁.2 = p₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
    apply Prod.ext
    · rw [← ha1, ← ha2, hy]
    · exact hy
  · rintro L ⟨hL, hcard, hneg⟩
    rcases exists_pair_of_ncard_eq_two hcard with ⟨u, ⟨huL, huG⟩, v, ⟨hvL, hvG⟩, huv⟩
    rcases huG with ⟨m₁, hm₁, k₁, hk₁, rfl⟩
    rcases hvG with ⟨m₂, hm₂, k₂, hk₂, rfl⟩
    have hneg_uv := hneg _ huL _ hvL huv
    -- WLOG m₁ < m₂ by swapping if needed
    have hex : ∃ a b c d : ℕ, a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ a < c ∧ d < b ∧
        ((a : ℝ), (b : ℝ)) ∈ L ∧ ((c : ℝ), (d : ℝ)) ∈ L := by
      have hm1le : m₁ ≤ n := Nat.lt_succ_iff.mp hm₁
      have hm2le : m₂ ≤ n := Nat.lt_succ_iff.mp hm₂
      have hk1le : k₁ ≤ n := Nat.lt_succ_iff.mp hk₁
      have hk2le : k₂ ≤ n := Nat.lt_succ_iff.mp hk₂
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · have hkgt : k₂ < k₁ := by
          by_contra hle
          push Not at hle
          have h1 : ((m₁ : ℝ) - (m₂ : ℝ)) < 0 := by
            have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt
            linarith
          have h2 : ((k₁ : ℝ) - (k₂ : ℝ)) ≤ 0 := by
            have : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hle
            linarith
          nlinarith
        exact ⟨m₁, k₁, m₂, k₂, hm1le, hk1le, hm2le, hk2le, hlt, hkgt, huL, hvL⟩
      · subst heq
        simp at hneg_uv
      · have hklt : k₁ < k₂ := by
          by_contra hle
          push Not at hle
          have h1 : (0 : ℝ) < (m₁ : ℝ) - (m₂ : ℝ) := by
            have : (m₂ : ℝ) < (m₁ : ℝ) := Nat.cast_lt.mpr hgt
            linarith
          have h2 : (0 : ℝ) ≤ (k₁ : ℝ) - (k₂ : ℝ) := by
            have : (k₂ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr hle
            linarith
          nlinarith
        exact ⟨m₂, k₂, m₁, k₁, hm2le, hk2le, hm1le, hk1le, hgt, hklt, hvL, huL⟩
    rcases hex with ⟨m₁, k₁, m₂, k₂, hm₁, hk₁, hm₂, hk₂, hm_lt, hk_lt, hp1, hp2⟩
    set da : ℝ := (m₂ : ℝ) - (m₁ : ℝ)
    set db : ℝ := (k₁ : ℝ) - (k₂ : ℝ)
    have hda : 0 < da := by
      have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm_lt
      linarith
    have hdb : 0 < db := by
      have : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hk_lt
      linarith
    have hdab : 0 < da + db := by linarith
    set y : ℝ := da / (da + db)
    set x : ℝ := (db * (m₁ : ℝ) + da * (k₁ : ℝ)) / (da + db)
    have hy0 : 0 < y := div_pos hda hdab
    have hy1 : y < 1 := (div_lt_one hdab).mpr (by linarith)
    have hx0 : 0 < x := by
      apply div_pos _ hdab
      have hm10 : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg m₁
      have hk1pos : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (show 1 ≤ k₁ by omega)
      nlinarith
    have hxn : x < (n : ℝ) := by
      rw [div_lt_iff₀ hdab]
      have hm1n : (m₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ n by omega)
      have hk1n : (k₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk₁
      nlinarith
    have hdual : dualLine (x, y) = L := by
      have hne12 : ((m₁ : ℝ), (k₁ : ℝ)) ≠ ((m₂ : ℝ), (k₂ : ℝ)) := by
        intro h
        have := congr_arg Prod.fst h
        have : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm_lt
        linarith
      rw [line_eq_affineSpan_of_mem hL hp1 hp2 hne12]
      have h1y : 1 - y = db / (da + db) := by
        dsimp [y]; field_simp [ne_of_gt hdab]; ring
      have heq1 : (1 - y) * (m₁ : ℝ) + y * (k₁ : ℝ) = x := by
        rw [h1y]; dsimp [x, y]; field_simp [ne_of_gt hdab]
      have heq2 : (1 - y) * (m₂ : ℝ) + y * (k₂ : ℝ) = x := by
        rw [h1y]; dsimp [x, y, da, db]; field_simp [ne_of_gt hdab]; ring
      exact (affineSpan_eq_linear_eq hne12 (Or.inr (ne_of_gt hy0)) heq1 heq2).symm
    refine ⟨(x, y), ⟨⟨hx0, hxn, hy0, hy1⟩, ?_⟩, hdual⟩
    rw [← dualLine_inter_grid_ncard_eq ⟨hx0, hxn, hy0, hy1⟩, hdual, hcard]

/-- Vertical reflection `(u, v) ↦ (u, n - v)` of the square `[0, n]²`. -/
def reflectPt (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, (n : ℝ) - p.2)

lemma reflectPt_involutive (n : ℕ) : Function.Involutive (reflectPt n) := by
  intro p; apply Prod.ext <;> simp [reflectPt]

lemma reflectPt_mem_gridPoints_iff (n : ℕ) (p : ℝ × ℝ) :
    reflectPt n p ∈ gridPoints (n + 1) ↔ p ∈ gridPoints (n + 1) := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    simp only [reflectPt] at h1 h2
    refine ⟨x, hx, n - y, by omega, ?_⟩
    apply Prod.ext
    · exact h1
    · rw [Nat.cast_sub (Nat.lt_succ_iff.mp hy)]; linarith
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x, hx, n - y, by omega, ?_⟩
    apply Prod.ext
    · rfl
    · simp only [reflectPt, Nat.cast_sub (Nat.lt_succ_iff.mp hy)]

lemma reflectPt_image_affineSpan (n : ℕ) {p q : ℝ × ℝ} (hpq : p ≠ q) :
    reflectPt n '' (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      (affineSpan ℝ ({reflectPt n p, reflectPt n q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  have hpq' : reflectPt n p ≠ reflectPt n q :=
    fun h => hpq ((reflectPt_involutive n).injective h)
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_affineSpan_pair_iff hpq] at hu
    rw [mem_affineSpan_pair_iff hpq']
    simp only [reflectPt]
    linarith
  · intro hr
    refine ⟨reflectPt n r, ?_, reflectPt_involutive n r⟩
    rw [mem_affineSpan_pair_iff hpq'] at hr
    rw [mem_affineSpan_pair_iff hpq]
    simp only [reflectPt] at hr ⊢
    linarith

lemma reflect_image_mem_posLines2 {n : ℕ} {L : Set (ℝ × ℝ)} (hL : L ∈ negLines2 n) :
    reflectPt n '' L ∈ posLines2 n := by
  rcases hL with ⟨⟨p, q, hpq, rfl⟩, hcard, hneg⟩
  have hpq' : reflectPt n p ≠ reflectPt n q :=
    fun h => hpq ((reflectPt_involutive n).injective h)
  refine ⟨⟨reflectPt n p, reflectPt n q, hpq', reflectPt_image_affineSpan n hpq⟩, ?_, ?_⟩
  · have hinter : (reflectPt n '' (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) ∩ gridPoints (n + 1) =
        reflectPt n '' ((affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩ gridPoints (n + 1)) := by
      ext r
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hrG⟩
        exact ⟨u, ⟨hu, (reflectPt_mem_gridPoints_iff n u).mp hrG⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huG⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, (reflectPt_mem_gridPoints_iff n u).mpr huG⟩
    rw [hinter, Set.ncard_image_of_injective _ (reflectPt_involutive n).injective, hcard]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h => huv (congr_arg _ h)
    have hlt := hneg u hu v hv huv'
    simp only [reflectPt]
    nlinarith

lemma reflect_image_mem_negLines2 {n : ℕ} {L : Set (ℝ × ℝ)} (hL : L ∈ posLines2 n) :
    reflectPt n '' L ∈ negLines2 n := by
  rcases hL with ⟨⟨p, q, hpq, rfl⟩, hcard, hpos⟩
  have hpq' : reflectPt n p ≠ reflectPt n q :=
    fun h => hpq ((reflectPt_involutive n).injective h)
  refine ⟨⟨reflectPt n p, reflectPt n q, hpq', reflectPt_image_affineSpan n hpq⟩, ?_, ?_⟩
  · have hinter : (reflectPt n '' (affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) ∩ gridPoints (n + 1) =
        reflectPt n '' ((affineSpan ℝ ({p, q} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩ gridPoints (n + 1)) := by
      ext r
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hrG⟩
        exact ⟨u, ⟨hu, (reflectPt_mem_gridPoints_iff n u).mp hrG⟩, rfl⟩
      · rintro ⟨u, ⟨hu, huG⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, (reflectPt_mem_gridPoints_iff n u).mpr huG⟩
    rw [hinter, Set.ncard_image_of_injective _ (reflectPt_involutive n).injective, hcard]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h => huv (congr_arg _ h)
    have hlt := hpos u hu v hv huv'
    simp only [reflectPt]
    nlinarith

lemma negLines2_ncard_eq_posLines2_ncard (n : ℕ) :
    (negLines2 n).ncard = (posLines2 n).ncard := by
  have hinv : ∀ s : Set (ℝ × ℝ), reflectPt n '' (reflectPt n '' s) = s := fun s => by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [reflectPt_involutive n y] using hy
    · intro hx
      exact ⟨reflectPt n x, ⟨x, hx, rfl⟩, reflectPt_involutive n x⟩
  refine Set.ncard_congr (fun L _ => reflectPt n '' L) ?_ ?_ ?_
  · intro L hL; exact reflect_image_mem_posLines2 hL
  · intro L₁ L₂ _ _ heq
    have h1 := congr_arg (Set.image (reflectPt n)) heq
    rwa [hinv, hinv] at h1
  · intro L hL
    exact ⟨reflectPt n '' L, reflect_image_mem_negLines2 hL, hinv L⟩

lemma zabolotskii (n : ℕ) (hn : 2 ≤ n) : 2 * a334701 n = a018809 (n + 1) := by
  unfold a018809
  rw [a334701_eq_negLines2_ncard]
  have hunion : {L : Set (ℝ × ℝ) | IsLine L ∧ (L ∩ gridPoints (n + 1)).ncard = 2} =
      negLines2 n ∪ posLines2 n := by
    ext L
    constructor
    · rintro ⟨hL, hcard⟩
      rcases exists_pair_of_ncard_eq_two hcard with ⟨a, ⟨haL, haG⟩, b, ⟨hbL, hbG⟩, hab⟩
      have hLab := line_eq_affineSpan_of_mem hL haL hbL hab
      rcases haG with ⟨ax, hax, ay, hay, rfl⟩
      rcases hbG with ⟨bx, hbx, by_, hby, rfl⟩
      have hne_x : (ax : ℝ) ≠ (bx : ℝ) := by
        intro heq
        have h3 : ({((ax : ℝ), (0 : ℝ)), ((ax : ℝ), (1 : ℝ)), ((ax : ℝ), (2 : ℝ))} : Set (ℝ × ℝ)) ⊆
            L ∩ gridPoints (n + 1) := by
          intro r hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨?_, ax, hax, 0, by omega, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
          · refine ⟨?_, ax, hax, 1, by omega, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
          · refine ⟨?_, ax, hax, 2, by omega, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
        have hle := Set.ncard_le_ncard h3 ((finite_gridPoints (n + 1)).subset Set.inter_subset_right)
        have hc3 : ({((ax : ℝ), (0 : ℝ)), ((ax : ℝ), (1 : ℝ)), ((ax : ℝ), (2 : ℝ))} : Set (ℝ × ℝ)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · simp
          · simp
        omega
      have hne_y : (ay : ℝ) ≠ (by_ : ℝ) := by
        intro heq
        have h3 : ({((0 : ℝ), (ay : ℝ)), ((1 : ℝ), (ay : ℝ)), ((2 : ℝ), (ay : ℝ))} : Set (ℝ × ℝ)) ⊆
            L ∩ gridPoints (n + 1) := by
          intro r hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨?_, 0, by omega, ay, hay, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
          · refine ⟨?_, 1, by omega, ay, hay, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
          · refine ⟨?_, 2, by omega, ay, hay, by simp⟩
            rw [hLab, mem_affineSpan_pair_iff hab]; simp [heq]
        have hle := Set.ncard_le_ncard h3 ((finite_gridPoints (n + 1)).subset Set.inter_subset_right)
        have hc3 : ({((0 : ℝ), (ay : ℝ)), ((1 : ℝ), (ay : ℝ)), ((2 : ℝ), (ay : ℝ))} : Set (ℝ × ℝ)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · simp
          · simp
        omega
      have hprod_ne : ((ax : ℝ) - (bx : ℝ)) * ((ay : ℝ) - (by_ : ℝ)) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hne_x) (sub_ne_zero.mpr hne_y)
      rcases lt_or_gt_of_ne hprod_ne with hneg_ab | hpos_ab
      · left
        refine ⟨hL, hcard, fun u hu v hv huv => ?_⟩
        rw [hLab, mem_affineSpan_pair_iff hab] at hu hv
        have hrel : (u.1 - v.1) * ((by_ : ℝ) - (ay : ℝ)) = (u.2 - v.2) * ((bx : ℝ) - (ax : ℝ)) := by
          linarith
        have hne1 : u.1 ≠ v.1 := by
          intro heq
          have : (u.2 - v.2) * ((bx : ℝ) - (ax : ℝ)) = 0 := by rw [heq, sub_self, zero_mul] at hrel; exact hrel.symm
          have : u.2 = v.2 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne_x.symm))
          exact huv (Prod.ext heq this)
        have hsq : 0 < (u.1 - v.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
        have hsq2 : 0 < ((bx : ℝ) - (ax : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_x.symm)
        have hmul : ((u.1 - v.1) * (u.2 - v.2)) * ((bx : ℝ) - (ax : ℝ)) ^ 2 =
            (u.1 - v.1) ^ 2 * (((ax : ℝ) - (bx : ℝ)) * ((ay : ℝ) - (by_ : ℝ))) := by
          linear_combination (u.1 - v.1) * ((bx : ℝ) - (ax : ℝ)) * hrel.symm
        nlinarith
      · right
        refine ⟨hL, hcard, fun u hu v hv huv => ?_⟩
        rw [hLab, mem_affineSpan_pair_iff hab] at hu hv
        have hrel : (u.1 - v.1) * ((by_ : ℝ) - (ay : ℝ)) = (u.2 - v.2) * ((bx : ℝ) - (ax : ℝ)) := by
          linarith
        have hne1 : u.1 ≠ v.1 := by
          intro heq
          have : (u.2 - v.2) * ((bx : ℝ) - (ax : ℝ)) = 0 := by rw [heq, sub_self, zero_mul] at hrel; exact hrel.symm
          have : u.2 = v.2 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne_x.symm))
          exact huv (Prod.ext heq this)
        have hsq : 0 < (u.1 - v.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
        have hsq2 : 0 < ((bx : ℝ) - (ax : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_x.symm)
        have hmul : ((u.1 - v.1) * (u.2 - v.2)) * ((bx : ℝ) - (ax : ℝ)) ^ 2 =
            (u.1 - v.1) ^ 2 * (((ax : ℝ) - (bx : ℝ)) * ((ay : ℝ) - (by_ : ℝ))) := by
          linear_combination (u.1 - v.1) * ((bx : ℝ) - (ax : ℝ)) * hrel.symm
        nlinarith
    · rintro (⟨hL, hcard, _⟩ | ⟨hL, hcard, _⟩) <;> exact ⟨hL, hcard⟩
  have hdisj : Disjoint (negLines2 n) (posLines2 n) := by
    rw [Set.disjoint_left]
    rintro L ⟨_, hcard, hneg⟩ ⟨_, _, hpos⟩
    rcases exists_pair_of_ncard_eq_two hcard with ⟨a, ⟨haL, _⟩, b, ⟨hbL, _⟩, hab⟩
    linarith [hneg a haL b hbL hab, hpos a haL b hbL hab]
  have hfinN : (negLines2 n).Finite :=
    (finite_lines2 (n + 1)).subset (fun _ h => ⟨h.1, h.2.1⟩)
  have hfinP : (posLines2 n).Finite :=
    (finite_lines2 (n + 1)).subset (fun _ h => ⟨h.1, h.2.1⟩)
  rw [hunion, Set.ncard_union_eq hdisj hfinN hfinP, ← negLines2_ncard_eq_posLines2_ncard, two_mul]

/-! ### Section 3: Primitive Steps, Inclusion-Exclusion, and Karlsson's Explicit Formula -/

/-- Ambient box of tuples `(x, y, a, b)` with `0 ≤ x, y ≤ n` and `1 ≤ a, b ≤ n`. -/
def stepBox (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n))

/-- Primitive steps `(x, y, a, b)` representing lines of positive slope through exactly 2 points
of `{0, ..., n}²`. -/
def primSteps (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    t.1 + t.2.2.1 ≤ n ∧ t.2.1 + t.2.2.2 ≤ n ∧
    Nat.Coprime t.2.2.1 t.2.2.2 ∧
    (t.1 < t.2.2.1 ∨ t.2.1 < t.2.2.2) ∧
    (n < t.1 + 2 * t.2.2.1 ∨ n < t.2.1 + 2 * t.2.2.2)

/-- Steps `(x, y, a, b)` scaled by `k` with `P, Q ∈ [0, n]²` and `S, R ∉ [0, n]²`. -/
def validSteps (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    t.1 + k * t.2.2.1 ≤ n ∧ t.2.1 + k * t.2.2.2 ≤ n ∧
    (t.1 < k * t.2.2.1 ∨ t.2.1 < k * t.2.2.2) ∧
    (n < t.1 + 2 * (k * t.2.2.1) ∨ n < t.2.1 + 2 * (k * t.2.2.2))

def stepsPQ (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    t.1 + k * t.2.2.1 ≤ n ∧ t.2.1 + k * t.2.2.2 ≤ n

def stepsPQR (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    t.1 + 2 * (k * t.2.2.1) ≤ n ∧ t.2.1 + 2 * (k * t.2.2.2) ≤ n

def stepsSPQ (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    k * t.2.2.1 ≤ t.1 ∧ k * t.2.2.2 ≤ t.2.1 ∧
    t.1 + k * t.2.2.1 ≤ n ∧ t.2.1 + k * t.2.2.2 ≤ n

def stepsSPQR (n k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (stepBox n).filter fun t =>
    k * t.2.2.1 ≤ t.1 ∧ k * t.2.2.2 ≤ t.2.1 ∧
    t.1 + 2 * (k * t.2.2.1) ≤ n ∧ t.2.1 + 2 * (k * t.2.2.2) ≤ n

lemma stepLine_inter_grid {n x y a b : ℕ}
    (hxa : x + a ≤ n) (hyb : y + b ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b)
    (hS : x < a ∨ y < b) (hR : n < x + 2 * a ∨ n < y + 2 * b) :
    (affineSpan ℝ ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) :
      Set (ℝ × ℝ)) ∩ gridPoints (n + 1) =
    {((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} := by
  have hpq : ((x : ℝ), (y : ℝ)) ≠ (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ)) := by
    intro h
    have h1 := congr_arg Prod.fst h
    have : x = x + a := Nat.cast_injective h1
    omega
  ext r
  constructor
  · rintro ⟨hrL, u, hu, v, hv, rfl⟩
    rw [mem_affineSpan_pair_iff hpq] at hrL
    simp only [Nat.cast_add, add_sub_cancel_left] at hrL
    have hint : ((u : ℤ) - (x : ℤ)) * (b : ℤ) = ((v : ℤ) - (y : ℤ)) * (a : ℤ) := by
      have : (((((u : ℤ) - (x : ℤ)) * (b : ℤ) : ℤ) : ℝ)) =
             ((((((v : ℤ) - (y : ℤ)) * (a : ℤ)) : ℤ) : ℝ)) := by
        push_cast; exact hrL
      exact Int.cast_injective this
    have hdvd : (a : ℤ) ∣ ((u : ℤ) - (x : ℤ)) := by
      have h1 : (a : ℤ) ∣ ((u : ℤ) - (x : ℤ)) * (b : ℤ) := ⟨(v : ℤ) - (y : ℤ), by linarith⟩
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).dvd_of_dvd_mul_right h1
    rcases hdvd with ⟨t, ht⟩
    have hvt : (v : ℤ) - (y : ℤ) = (b : ℤ) * t := by
      have ha0 : (a : ℤ) ≠ 0 := by omega
      apply mul_right_cancel₀ ha0
      linear_combination -hint + (b : ℤ) * ht
    have hu_le : u ≤ n := Nat.lt_succ_iff.mp hu
    have hv_le : v ≤ n := Nat.lt_succ_iff.mp hv
    have ht0 : 0 ≤ t := by
      by_contra hlt
      have ht_le : t ≤ -1 := by omega
      rcases hS with hxa' | hyb'
      · have : (a : ℤ) * t ≤ -(a : ℤ) := by nlinarith
        omega
      · have : (b : ℤ) * t ≤ -(b : ℤ) := by nlinarith
        omega
    have ht1 : t ≤ 1 := by
      by_contra hgt
      have ht_ge : 2 ≤ t := by omega
      rcases hR with hxa' | hyb'
      · have : 2 * (a : ℤ) ≤ (a : ℤ) * t := by nlinarith
        omega
      · have : 2 * (b : ℤ) ≤ (b : ℤ) * t := by nlinarith
        omega
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · left
      have hux : u = x := by omega
      have hvy : v = y := by omega
      subst hux; subst hvy; rfl
    · right
      have hux : u = x + a := by omega
      have hvy : v = y + b := by omega
      subst hux; subst hvy; rfl
  · rintro (rfl | rfl)
    · exact ⟨left_mem_affineSpan_pair ℝ _ _, x, by omega, y, by omega, rfl⟩
    · exact ⟨right_mem_affineSpan_pair ℝ _ _, x + a, by omega, y + b, by omega, rfl⟩

lemma posLines2_ncard_eq_primSteps_card (n : ℕ) :
    (posLines2 n).ncard = (primSteps n).card := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr
    (fun t _ => (affineSpan ℝ ({((t.1 : ℝ), (t.2.1 : ℝ)),
      (((t.1 + t.2.2.1 : ℕ) : ℝ), ((t.2.1 + t.2.2.2 : ℕ) : ℝ))} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))
    ?_ ?_ ?_
  · rintro ⟨x, y, a, b⟩ ht
    simp only [Finset.mem_coe, primSteps, stepBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨_, _, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, hxa, hyb, hcop, hS, hR⟩
    have hpq : ((x : ℝ), (y : ℝ)) ≠ (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ)) := by
      intro h
      have : x = x + a := Nat.cast_injective (congr_arg Prod.fst h)
      omega
    refine ⟨⟨_, _, hpq, rfl⟩, ?_, ?_⟩
    · rw [stepLine_inter_grid hxa hyb ha1 hb1 hcop hS hR]
      rw [Set.ncard_pair hpq]
    · intro u hu v hv huv
      rw [mem_affineSpan_pair_iff hpq] at hu hv
      simp only [Nat.cast_add, add_sub_cancel_left] at hu hv
      have hrel : (u.1 - v.1) * (b : ℝ) = (u.2 - v.2) * (a : ℝ) := by linarith
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hne1 : u.1 ≠ v.1 := by
        intro heq
        have : u.2 - v.2 = 0 := by nlinarith
        exact huv (Prod.ext heq (by linarith))
      have hsq : 0 < (u.1 - v.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
      have hmul : (u.1 - v.1) * (u.2 - v.2) * (a : ℝ) = (u.1 - v.1) ^ 2 * (b : ℝ) := by
        linear_combination -(u.1 - v.1) * hrel
      nlinarith
  · rintro ⟨x₁, y₁, a₁, b₁⟩ ⟨x₂, y₂, a₂, b₂⟩ ht₁ ht₂ heq
    simp only [Finset.mem_coe, primSteps, stepBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at ht₁ ht₂
    rcases ht₁ with ⟨⟨_, _, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, hxa1, hyb1, hcop1, hS1, hR1⟩
    rcases ht₂ with ⟨⟨_, _, ⟨ha2, _⟩, ⟨hb2, _⟩⟩, hxa2, hyb2, hcop2, hS2, hR2⟩
    have hint : ({((x₁ : ℝ), (y₁ : ℝ)), (((x₁ + a₁ : ℕ) : ℝ), ((y₁ + b₁ : ℕ) : ℝ))} : Set (ℝ × ℝ)) =
                {((x₂ : ℝ), (y₂ : ℝ)), (((x₂ + a₂ : ℕ) : ℝ), ((y₂ + b₂ : ℕ) : ℝ))} := by
      rw [← stepLine_inter_grid hxa1 hyb1 ha1 hb1 hcop1 hS1 hR1,
          ← stepLine_inter_grid hxa2 hyb2 ha2 hb2 hcop2 hS2 hR2, heq]
    have hmem1 : ((x₁ : ℝ), (y₁ : ℝ)) ∈ ({((x₂ : ℝ), (y₂ : ℝ)), (((x₂ + a₂ : ℕ) : ℝ), ((y₂ + b₂ : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
      rw [← hint]; left; rfl
    have hmem2 : ((x₂ : ℝ), (y₂ : ℝ)) ∈ ({((x₁ : ℝ), (y₁ : ℝ)), (((x₁ + a₁ : ℕ) : ℝ), ((y₁ + b₁ : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
      rw [hint]; left; rfl
    have hmem3 : (((x₁ + a₁ : ℕ) : ℝ), ((y₁ + b₁ : ℕ) : ℝ)) ∈ ({((x₂ : ℝ), (y₂ : ℝ)), (((x₂ + a₂ : ℕ) : ℝ), ((y₂ + b₂ : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
      rw [← hint]; right; rfl
    have hx12 : x₁ = x₂ ∧ y₁ = y₂ := by
      rcases hmem1 with h1 | h1
      · exact ⟨Nat.cast_injective (congr_arg Prod.fst h1), Nat.cast_injective (congr_arg Prod.snd h1)⟩
      · rcases hmem2 with h2 | h2
        · exact ⟨(Nat.cast_injective (congr_arg Prod.fst h2)).symm, (Nat.cast_injective (congr_arg Prod.snd h2)).symm⟩
        · have hx1 : x₁ = x₂ + a₂ := Nat.cast_injective (congr_arg Prod.fst h1)
          have hx2 : x₂ = x₁ + a₁ := Nat.cast_injective (congr_arg Prod.fst h2)
          omega
    rcases hx12 with ⟨rfl, rfl⟩
    rcases hmem3 with h3 | h3
    · have : x₁ + a₁ = x₁ := Nat.cast_injective (congr_arg Prod.fst h3)
      omega
    · have ha_eq : x₁ + a₁ = x₁ + a₂ := Nat.cast_injective (congr_arg Prod.fst h3)
      have hb_eq : y₁ + b₁ = y₁ + b₂ := Nat.cast_injective (congr_arg Prod.snd h3)
      have : a₁ = a₂ := by omega
      have : b₁ = b₂ := by omega
      subst_vars; rfl
  · rintro L ⟨hL, hcard, hpos⟩
    rcases exists_pair_of_ncard_eq_two hcard with ⟨u, ⟨huL, huG⟩, v, ⟨hvL, hvG⟩, huv⟩
    rcases huG with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases hvG with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    have hpos_uv := hpos _ huL _ hvL huv
    have hex : ∃ x y x' y' : ℕ, x ≤ n ∧ y ≤ n ∧ x' ≤ n ∧ y' ≤ n ∧ x < x' ∧ y < y' ∧
        ((x : ℝ), (y : ℝ)) ∈ L ∧ ((x' : ℝ), (y' : ℝ)) ∈ L := by
      have hx1le : x₁ ≤ n := Nat.lt_succ_iff.mp hx₁
      have hx2le : x₂ ≤ n := Nat.lt_succ_iff.mp hx₂
      have hy1le : y₁ ≤ n := Nat.lt_succ_iff.mp hy₁
      have hy2le : y₂ ≤ n := Nat.lt_succ_iff.mp hy₂
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · have hylt : y₁ < y₂ := by
          by_contra hle; push Not at hle
          have h1 : (x₁ : ℝ) < (x₂ : ℝ) := Nat.cast_lt.mpr hlt
          have h2 : (y₂ : ℝ) ≤ (y₁ : ℝ) := Nat.cast_le.mpr hle
          nlinarith
        exact ⟨x₁, y₁, x₂, y₂, hx1le, hy1le, hx2le, hy2le, hlt, hylt, huL, hvL⟩
      · subst heq; simp at hpos_uv
      · have hygt : y₂ < y₁ := by
          by_contra hle; push Not at hle
          have h1 : (x₂ : ℝ) < (x₁ : ℝ) := Nat.cast_lt.mpr hgt
          have h2 : (y₁ : ℝ) ≤ (y₂ : ℝ) := Nat.cast_le.mpr hle
          nlinarith
        exact ⟨x₂, y₂, x₁, y₁, hx2le, hy2le, hx1le, hy1le, hgt, hygt, hvL, huL⟩
    rcases hex with ⟨x, y, x', y', hxle, hyle, hx'le, hy'le, hxlt, hylt, hp1, hp2⟩
    set a := x' - x
    set b := y' - y
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hxa : x + a = x' := by omega
    have hyb : y + b = y' := by omega
    have hne12 : ((x : ℝ), (y : ℝ)) ≠ (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ)) := by
      intro h; have : x = x + a := Nat.cast_injective (congr_arg Prod.fst h); omega
    have hL_eq : L = (affineSpan ℝ ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [hxa, hyb]
      exact line_eq_affineSpan_of_mem hL hp1 hp2 (by rw [← hxa, ← hyb]; exact hne12)
    have hpair_sub : ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) ⊆
        L ∩ gridPoints (n + 1) := by
      rintro r (rfl | rfl)
      · exact ⟨hp1, x, by omega, y, by omega, rfl⟩
      · exact ⟨by rw [hxa, hyb]; exact hp2, x + a, by omega, y + b, by omega, rfl⟩
    have hpair_eq : L ∩ gridPoints (n + 1) =
        {((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} := by
      have hfin : (L ∩ gridPoints (n + 1)).Finite :=
        (finite_gridPoints (n + 1)).subset Set.inter_subset_right
      exact (Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hcard, Set.ncard_pair hne12]) hfin).symm
    have hcop : Nat.Coprime a b := by
      by_contra hnc
      set d := Nat.gcd a b
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
      have hd_gt1 : 1 < d := by
        have : d ≠ 1 := hnc
        omega
      have hda : d ∣ a := Nat.gcd_dvd_left a b
      have hdb : d ∣ b := Nat.gcd_dvd_right a b
      set qx := x + a / d
      set qy := y + b / d
      have hqL : ((qx : ℝ), (qy : ℝ)) ∈ L := by
        rw [hL_eq, mem_affineSpan_pair_iff hne12]
        dsimp only [qx, qy]
        simp only [Nat.cast_add, add_sub_cancel_left]
        have h1 : (a / d : ℕ) * d = a := Nat.div_mul_cancel hda
        have h2 : (b / d : ℕ) * d = b := Nat.div_mul_cancel hdb
        have h1R : ((a / d : ℕ) : ℝ) * (d : ℝ) = (a : ℝ) := by exact_mod_cast h1
        have h2R : ((b / d : ℕ) : ℝ) * (d : ℝ) = (b : ℝ) := by exact_mod_cast h2
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        apply mul_right_cancel₀ hdR
        linear_combination (b : ℝ) * h1R - (a : ℝ) * h2R
      have hqG : ((qx : ℝ), (qy : ℝ)) ∈ gridPoints (n + 1) := by
        have had : a / d ≤ a := Nat.div_le_self a d
        have hbd : b / d ≤ b := Nat.div_le_self b d
        exact ⟨qx, by omega, qy, by omega, rfl⟩
      have hqmem : ((qx : ℝ), (qy : ℝ)) ∈ ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
        rw [← hpair_eq]; exact ⟨hqL, hqG⟩
      rcases hqmem with hq1 | hq2
      · have hqx : x + a / d = x := Nat.cast_injective (congr_arg Prod.fst hq1)
        have hpos_div : 0 < a / d := Nat.div_pos (Nat.le_of_dvd (by omega) hda) hd_pos
        omega
      · have hqx : x + a / d = x + a := Nat.cast_injective (congr_arg Prod.fst hq2)
        have hlt_div : a / d < a := Nat.div_lt_self (by omega) hd_gt1
        omega
    have hS : x < a ∨ y < b := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hax, hby⟩
      have hsL : (((x - a : ℕ) : ℝ), ((y - b : ℕ) : ℝ)) ∈ L := by
        rw [hL_eq, mem_affineSpan_pair_iff hne12]
        simp only [Nat.cast_add, add_sub_cancel_left, Nat.cast_sub hax, Nat.cast_sub hby]
        ring
      have hsG : (((x - a : ℕ) : ℝ), ((y - b : ℕ) : ℝ)) ∈ gridPoints (n + 1) :=
        ⟨x - a, by omega, y - b, by omega, rfl⟩
      have hsmem : (((x - a : ℕ) : ℝ), ((y - b : ℕ) : ℝ)) ∈ ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
        rw [← hpair_eq]; exact ⟨hsL, hsG⟩
      rcases hsmem with hs1 | hs2
      · have : x - a = x := Nat.cast_injective (congr_arg Prod.fst hs1); omega
      · have : x - a = x + a := Nat.cast_injective (congr_arg Prod.fst hs2); omega
    have hR : n < x + 2 * a ∨ n < y + 2 * b := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hx2a, hy2b⟩
      have hrL : (((x + 2 * a : ℕ) : ℝ), ((y + 2 * b : ℕ) : ℝ)) ∈ L := by
        rw [hL_eq, mem_affineSpan_pair_iff hne12]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hrG : (((x + 2 * a : ℕ) : ℝ), ((y + 2 * b : ℕ) : ℝ)) ∈ gridPoints (n + 1) :=
        ⟨x + 2 * a, by omega, y + 2 * b, by omega, rfl⟩
      have hrmem : (((x + 2 * a : ℕ) : ℝ), ((y + 2 * b : ℕ) : ℝ)) ∈ ({((x : ℝ), (y : ℝ)), (((x + a : ℕ) : ℝ), ((y + b : ℕ) : ℝ))} : Set (ℝ × ℝ)) := by
        rw [← hpair_eq]; exact ⟨hrL, hrG⟩
      rcases hrmem with hr1 | hr2
      · have : x + 2 * a = x := Nat.cast_injective (congr_arg Prod.fst hr1); omega
      · have : x + 2 * a = x + a := Nat.cast_injective (congr_arg Prod.fst hr2); omega
    refine ⟨(x, y, a, b), ?_, hL_eq.symm⟩
    simp only [Finset.mem_coe, primSteps, stepBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, hcop, hS, hR⟩

/-- 1D slice count: pairs `(x, a)` with `1 ≤ a`, `x + m * a ≤ n`. -/
def slice1D (m n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.Icc 1 n).filter fun p => p.1 + m * p.2 ≤ n

lemma card_slice1D (d n k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((slice1D (d * k) n).card : ℤ) = karlssonG d n k := by
  have hdk : 0 < d * k := Nat.mul_pos hd hk
  have hcard : (slice1D (d * k) n).card =
      ∑ a ∈ Finset.Icc 1 (n / (d * k)), (n + 1 - d * k * a) := by
    have hbi : slice1D (d * k) n =
        (Finset.Icc 1 (n / (d * k))).biUnion (fun a => (Finset.range (n + 1 - d * k * a)).map
          ⟨fun x => (x, a), fun x₁ x₂ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨x, a⟩
      simp only [slice1D, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨_, ⟨ha1, _⟩⟩, hle⟩
        have ha_div : a ≤ n / (d * k) := (Nat.le_div_iff_mul_le hdk).mpr (by rw [mul_comm]; omega)
        refine ⟨a, ⟨ha1, ha_div⟩, x, by omega, rfl⟩
      · rintro ⟨a', ⟨ha1, ha_div⟩, x', hx', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hmul : d * k * a' ≤ n := by
          have := (Nat.le_div_iff_mul_le hdk).mp ha_div
          linarith [mul_comm a' (d * k)]
        have ha_le_n : a' ≤ n := by
          have : 1 * a' ≤ d * k * a' := Nat.mul_le_mul_right a' hdk
          omega
        exact ⟨⟨by omega, ⟨ha1, ha_le_n⟩⟩, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      simp
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm
  rw [hcard, karlssonG, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hmul : d * k * i ≤ n := by
    have := (Nat.le_div_iff_mul_le hdk).mp hi.2
    linarith [mul_comm i (d * k)]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma card_stepsPQ (n k : ℕ) (hk : 1 ≤ k) :
    ((stepsPQ n k).card : ℤ) = karlssonG 1 n k ^ 2 := by
  have hcard : (stepsPQ n k).card = (slice1D (1 * k) n).card * (slice1D (1 * k) n).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ => ((t.1, t.2.2.1), (t.2.1, t.2.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, a, b⟩ ht
      simp only [stepsPQ, stepBox, slice1D, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨⟨ht.1.1, ht.1.2.2.1⟩, by simpa using ht.2.1⟩,
             ⟨⟨ht.1.2.1, ht.1.2.2.2⟩, by simpa using ht.2.2⟩⟩
    · rintro ⟨x₁, y₁, a₁, b₁⟩ _ ⟨x₂, y₂, a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · rintro ⟨⟨x, a⟩, ⟨y, b⟩⟩ hp
      simp only [slice1D, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp
      refine ⟨(x, y, a, b), ?_, rfl⟩
      simp only [stepsPQ, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1, hp.2.1.1, hp.1.1.2, hp.2.1.2⟩, by simpa using hp.1.2, by simpa using hp.2.2⟩
  rw [hcard, Nat.cast_mul, card_slice1D 1 n k (by omega) hk, sq]

lemma card_stepsPQR (n k : ℕ) (hk : 1 ≤ k) :
    ((stepsPQR n k).card : ℤ) = karlssonG 2 n k ^ 2 := by
  have hcard : (stepsPQR n k).card = (slice1D (2 * k) n).card * (slice1D (2 * k) n).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ => ((t.1, t.2.2.1), (t.2.1, t.2.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, a, b⟩ ht
      simp only [stepsPQR, stepBox, slice1D, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at ht ⊢
      exact ⟨⟨⟨ht.1.1, ht.1.2.2.1⟩, by linarith [mul_assoc 2 k a]⟩,
             ⟨⟨ht.1.2.1, ht.1.2.2.2⟩, by linarith [mul_assoc 2 k b]⟩⟩
    · rintro ⟨x₁, y₁, a₁, b₁⟩ _ ⟨x₂, y₂, a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · rintro ⟨⟨x, a⟩, ⟨y, b⟩⟩ hp
      simp only [slice1D, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp
      refine ⟨(x, y, a, b), ?_, rfl⟩
      simp only [stepsPQR, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1, hp.2.1.1, hp.1.1.2, hp.2.1.2⟩,
        by linarith [mul_assoc 2 k a], by linarith [mul_assoc 2 k b]⟩
  rw [hcard, Nat.cast_mul, card_slice1D 2 n k (by omega) hk, sq]

lemma card_stepsSPQ (n k : ℕ) (hk : 1 ≤ k) :
    ((stepsSPQ n k).card : ℤ) = karlssonG 2 n k ^ 2 := by
  have hcard : (stepsSPQ n k).card = (slice1D (2 * k) n).card * (slice1D (2 * k) n).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ => ((t.1 - k * t.2.2.1, t.2.2.1), (t.2.1 - k * t.2.2.2, t.2.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, a, b⟩ ht
      simp only [stepsSPQ, stepBox, slice1D, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at ht ⊢
      rcases ht with ⟨⟨hx, hy, ha, hb⟩, hkx, hky, hxa, hyb⟩
      refine ⟨⟨⟨by omega, ha⟩, ?_⟩, ⟨⟨by omega, hb⟩, ?_⟩⟩
      · have : 2 * k * a = k * a + k * a := by ring
        omega
      · have : 2 * k * b = k * b + k * b := by ring
        omega
    · rintro ⟨x₁, y₁, a₁, b₁⟩ ht₁ ⟨x₂, y₂, a₂, b₂⟩ ht₂ h
      simp only [stepsSPQ, Finset.mem_filter] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
      have hx' : x₁ = x₂ := by omega
      have hy' : y₁ = y₂ := by omega
      subst hx'; subst hy'; rfl
    · rintro ⟨⟨x', a⟩, ⟨y', b⟩⟩ hp
      simp only [slice1D, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨_, ha⟩, hxa⟩, ⟨⟨_, hb⟩, hyb⟩⟩
      have h2a : 2 * k * a = k * a + k * a := by ring
      have h2b : 2 * k * b = k * b + k * b := by ring
      refine ⟨(x' + k * a, y' + k * b, a, b), ?_, ?_⟩
      · simp only [stepsSPQ, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_Icc]
        exact ⟨⟨by omega, by omega, ha, hb⟩, by omega, by omega, by omega, by omega⟩
      · simp
  rw [hcard, Nat.cast_mul, card_slice1D 2 n k (by omega) hk, sq]

lemma card_stepsSPQR (n k : ℕ) (hk : 1 ≤ k) :
    ((stepsSPQR n k).card : ℤ) = karlssonG 3 n k ^ 2 := by
  have hcard : (stepsSPQR n k).card = (slice1D (3 * k) n).card * (slice1D (3 * k) n).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ => ((t.1 - k * t.2.2.1, t.2.2.1), (t.2.1 - k * t.2.2.2, t.2.2.2))) ?_ ?_ ?_
    · rintro ⟨x, y, a, b⟩ ht
      simp only [stepsSPQR, stepBox, slice1D, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_Icc] at ht ⊢
      rcases ht with ⟨⟨hx, hy, ha, hb⟩, hkx, hky, hxa, hyb⟩
      refine ⟨⟨⟨by omega, ha⟩, ?_⟩, ⟨⟨by omega, hb⟩, ?_⟩⟩
      · have : 3 * k * a = k * a + 2 * (k * a) := by ring
        omega
      · have : 3 * k * b = k * b + 2 * (k * b) := by ring
        omega
    · rintro ⟨x₁, y₁, a₁, b₁⟩ ht₁ ⟨x₂, y₂, a₂, b₂⟩ ht₂ h
      simp only [stepsSPQR, Finset.mem_filter] at ht₁ ht₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
      have hx' : x₁ = x₂ := by omega
      have hy' : y₁ = y₂ := by omega
      subst hx'; subst hy'; rfl
    · rintro ⟨⟨x', a⟩, ⟨y', b⟩⟩ hp
      simp only [slice1D, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨_, ha⟩, hxa⟩, ⟨⟨_, hb⟩, hyb⟩⟩
      have h3a : 3 * k * a = k * a + 2 * (k * a) := by ring
      have h3b : 3 * k * b = k * b + 2 * (k * b) := by ring
      refine ⟨(x' + k * a, y' + k * b, a, b), ?_, ?_⟩
      · simp only [stepsSPQR, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_Icc]
        exact ⟨⟨by omega, by omega, ha, hb⟩, by omega, by omega, by omega, by omega⟩
      · simp
  rw [hcard, Nat.cast_mul, card_slice1D 3 n k (by omega) hk, sq]

lemma card_validSteps (n k : ℕ) (hk : 1 ≤ k) :
    ((validSteps n k).card : ℤ) =
      karlssonG 1 n k ^ 2 - 2 * karlssonG 2 n k ^ 2 + karlssonG 3 n k ^ 2 := by
  have hsub : stepsPQR n k ∪ stepsSPQ n k ⊆ stepsPQ n k := by
    intro t ht
    simp only [Finset.mem_union, stepsPQR, stepsSPQ, stepsPQ, Finset.mem_filter] at ht ⊢
    rcases ht with ⟨hb, h1, h2⟩ | ⟨hb, _, _, h1, h2⟩
    · exact ⟨hb, by omega, by omega⟩
    · exact ⟨hb, h1, h2⟩
  have hsdiff : validSteps n k = stepsPQ n k \ (stepsPQR n k ∪ stepsSPQ n k) := by
    ext t
    simp only [validSteps, stepsPQ, stepsPQR, stepsSPQ, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro ⟨hb, h1, h2, h3, h4⟩
      refine ⟨⟨hb, h1, h2⟩, ?_⟩
      rintro (⟨_, h5, h6⟩ | ⟨_, h5, h6, _, _⟩) <;> omega
    · rintro ⟨⟨hb, h1, h2⟩, hnot⟩
      refine ⟨hb, h1, h2, ?_, ?_⟩
      · by_contra hc; push Not at hc
        exact hnot (Or.inr ⟨hb, hc.1, hc.2, h1, h2⟩)
      · by_contra hc; push Not at hc
        exact hnot (Or.inl ⟨hb, hc.1, hc.2⟩)
  have hinter : stepsPQR n k ∩ stepsSPQ n k = stepsSPQR n k := by
    ext t
    simp only [stepsPQR, stepsSPQ, stepsSPQR, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, h1, h2⟩, ⟨_, h3, h4, _, _⟩⟩
      exact ⟨hb, h3, h4, h1, h2⟩
    · rintro ⟨hb, h3, h4, h1, h2⟩
      exact ⟨⟨hb, h1, h2⟩, ⟨hb, h3, h4, by omega, by omega⟩⟩
  have h1 : (validSteps n k).card + (stepsPQR n k ∪ stepsSPQ n k).card = (stepsPQ n k).card := by
    rw [hsdiff, Finset.card_sdiff_add_card_eq_card hsub]
  have h2 : (stepsPQR n k ∪ stepsSPQ n k).card + (stepsSPQR n k).card =
      (stepsPQR n k).card + (stepsSPQ n k).card := by
    rw [← hinter, Finset.card_union_add_card_inter]
  have h1z : ((validSteps n k).card : ℤ) + ((stepsPQR n k ∪ stepsSPQ n k).card : ℤ) =
      ((stepsPQ n k).card : ℤ) := by exact_mod_cast h1
  have h2z : ((stepsPQR n k ∪ stepsSPQ n k).card : ℤ) + ((stepsSPQR n k).card : ℤ) =
      ((stepsPQR n k).card : ℤ) + ((stepsSPQ n k).card : ℤ) := by exact_mod_cast h2
  rw [card_stepsPQ n k hk] at h1z
  rw [card_stepsPQR n k hk, card_stepsSPQ n k hk, card_stepsSPQR n k hk] at h2z
  linarith

lemma sum_moebius_divisors_eq (g : ℕ) :
    ∑ k ∈ g.divisors, ArithmeticFunction.moebius k = if g = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ArithmeticFunction.moebius d * ((if e = 0 then 0 else 1 : ℕ) : ℤ))]
  apply Finset.sum_congr rfl
  intro d hd
  have hg0 : g ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hgd : g / d ≠ 0 := by
    have hd_le : d ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) (Nat.dvd_of_mem_divisors hd)
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    exact Nat.ne_of_gt (Nat.div_pos hd_le hd_pos)
  simp [hgd]

lemma card_primSteps_eq_moebius_sum (n : ℕ) :
    ((primSteps n).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k * ((validSteps n k).card : ℤ) := by
  have hprim : ((primSteps n).card : ℤ) =
      ∑ t ∈ validSteps n 1, if Nat.gcd t.2.2.1 t.2.2.2 = 1 then (1 : ℤ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext ⟨x, y, a, b⟩
    simp only [primSteps, validSteps, Nat.Coprime, Finset.mem_filter, one_mul]
    tauto
  rw [hprim]
  have hstep1 :
      ∑ t ∈ validSteps n 1, (if Nat.gcd t.2.2.1 t.2.2.2 = 1 then (1 : ℤ) else 0) =
      ∑ t ∈ validSteps n 1, ∑ k ∈ Finset.Icc 1 n,
        if k ∣ t.2.2.1 ∧ k ∣ t.2.2.2 then ArithmeticFunction.moebius k else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [← sum_moebius_divisors_eq (Nat.gcd t.2.2.1 t.2.2.2)]
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [validSteps, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hk1, _⟩, hka, hkb⟩
      exact ⟨⟨hka, hkb⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))⟩
    · rintro ⟨⟨hka, hkb⟩, hgne⟩
      have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        have : t.2.2.1 = 0 := zero_dvd_iff.mp hka
        omega
      have hkle : k ≤ n := le_trans (Nat.le_of_dvd (by omega) hka) ht.1.2.2.1.2
      exact ⟨⟨hkpos, hkle⟩, hka, hkb⟩
  rw [hstep1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  refine Finset.card_bij (fun t _ => (t.1, t.2.1, t.2.2.1 / k, t.2.2.2 / k)) ?_ ?_ ?_
  · rintro ⟨x, y, a, b⟩ ht
    simp only [Finset.mem_filter, validSteps, stepBox, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, one_mul] at ht ⊢
    rcases ht with ⟨⟨⟨hx, hy, ⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hxa, hyb, hS, hR⟩, hka, hkb⟩
    have ha' : k * (a / k) = a := Nat.mul_div_cancel' hka
    have hb' : k * (b / k) = b := Nat.mul_div_cancel' hkb
    have ha_pos : 1 ≤ a / k := Nat.div_pos (Nat.le_of_dvd (by omega) hka) (by omega)
    have hb_pos : 1 ≤ b / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkb) (by omega)
    have ha_le : a / k ≤ n := le_trans (Nat.div_le_self a k) han
    have hb_le : b / k ≤ n := le_trans (Nat.div_le_self b k) hbn
    rw [ha', hb']
    exact ⟨⟨hx, hy, ⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩, hxa, hyb, hS, hR⟩
  · rintro ⟨x₁, y₁, a₁, b₁⟩ ht₁ ⟨x₂, y₂, a₂, b₂⟩ ht₂ heq
    simp only [Finset.mem_filter] at ht₁ ht₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, ha, hb⟩
    have ha1 : a₁ = k * (a₁ / k) := (Nat.mul_div_cancel' ht₁.2.1).symm
    have ha2 : a₂ = k * (a₂ / k) := (Nat.mul_div_cancel' ht₂.2.1).symm
    have hb1 : b₁ = k * (b₁ / k) := (Nat.mul_div_cancel' ht₁.2.2).symm
    have hb2 : b₂ = k * (b₂ / k) := (Nat.mul_div_cancel' ht₂.2.2).symm
    rw [ha1, ha2, ha, hb1, hb2, hb]
  · rintro ⟨x, y, a', b'⟩ ht
    simp only [validSteps, stepBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht
    rcases ht with ⟨⟨hx, hy, ⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hxa, hyb, hS, hR⟩
    refine ⟨(x, y, k * a', k * b'), ?_, ?_⟩
    · simp only [Finset.mem_filter, validSteps, stepBox, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc, one_mul]
      have hka1 : 1 ≤ k * a' := Nat.mul_pos hk.1 ha1
      have hkb1 : 1 ≤ k * b' := Nat.mul_pos hk.1 hb1
      exact ⟨⟨⟨hx, hy, ⟨hka1, by omega⟩, ⟨hkb1, by omega⟩⟩, hxa, hyb, hS, hR⟩,
        dvd_mul_right k a', dvd_mul_right k b'⟩
    · simp [Nat.mul_div_cancel_left _ (show 0 < k by omega)]

lemma karlsson_formula (n : ℕ) :
    (a334701 n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.moebius k *
          (karlssonG 1 n k ^ 2 - 2 * karlssonG 2 n k ^ 2 + karlssonG 3 n k ^ 2) := by
  rw [a334701_eq_negLines2_ncard, negLines2_ncard_eq_posLines2_ncard,
      posLines2_ncard_eq_primSteps_card, card_primSteps_eq_moebius_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [card_validSteps n k (Finset.mem_Icc.mp hk).1]

/-! ### Section 4: Sloane's Asymptotic Conjecture (`C = 11 / 12`) -/

lemma sum_Icc_nat_id (q : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 q, (i : ℤ) = (q : ℤ) * ((q : ℤ) + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1), mul_add, ih]
    push_cast; ring

lemma karlssonG_closed (d n k : ℕ) :
    2 * ((d : ℤ) * (k : ℤ)) * karlssonG d n k =
      ((n : ℤ) - ((n % (d * k) : ℕ) : ℤ)) *
        ((n : ℤ) + ((n % (d * k) : ℕ) : ℤ) + 2 - (d : ℤ) * (k : ℤ)) := by
  set m := d * k
  set q := n / m
  set r := n % m
  have hdiv : m * q + r = n := Nat.div_add_mod n m
  have hdivZ : (m : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
  have hmZ : (m : ℤ) = (d : ℤ) * (k : ℤ) := by push_cast [m]; rfl
  have hG : karlssonG d n k = (q : ℤ) * ((n : ℤ) + 1) - (m : ℤ) * ∑ i ∈ Finset.Icc 1 q, (i : ℤ) := by
    unfold karlssonG
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmZ]
  have h2G : 2 * karlssonG d n k = 2 * (q : ℤ) * ((n : ℤ) + 1) - (m : ℤ) * ((q : ℤ) * ((q : ℤ) + 1)) := by
    rw [hG, mul_sub]
    have h2m : 2 * ((m : ℤ) * ∑ i ∈ Finset.Icc 1 q, (i : ℤ)) =
        (m : ℤ) * (2 * ∑ i ∈ Finset.Icc 1 q, (i : ℤ)) := by ring
    rw [h2m, sum_Icc_nat_id]
    ring
  rw [← hmZ]
  have hstep : 2 * (m : ℤ) * karlssonG d n k = (m : ℤ) * (2 * karlssonG d n k) := by ring
  rw [hstep, h2G]
  have hmq : (m : ℤ) * (q : ℤ) = (n : ℤ) - (r : ℤ) := by linarith
  have hre : (m : ℤ) * (2 * (q : ℤ) * ((n : ℤ) + 1) - (m : ℤ) * ((q : ℤ) * ((q : ℤ) + 1))) =
      2 * ((m : ℤ) * (q : ℤ)) * ((n : ℤ) + 1) - ((m : ℤ) * (q : ℤ)) * (((m : ℤ) * (q : ℤ)) + (m : ℤ)) := by
    ring
  rw [hre, hmq]
  ring

lemma karlssonG_abs_sub_le (d n k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    |(karlssonG d n k : ℝ) - (n : ℝ) ^ 2 / (2 * (d : ℝ) * (k : ℝ))| ≤ 2 * (n : ℝ) := by
  have hdk_pos : (0 : ℝ) < (d : ℝ) * (k : ℝ) := by positivity
  have h2dk_pos : (0 : ℝ) < 2 * (d : ℝ) * (k : ℝ) := by positivity
  set r : ℕ := n % (d * k)
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mod_le n (d * k)
  have hr_lt_dk : (r : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
    have : r < d * k := Nat.mod_lt n (Nat.mul_pos hd hk)
    exact_mod_cast le_of_lt this
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hdk1 : (1 : ℝ) ≤ (d : ℝ) * (k : ℝ) := by exact_mod_cast Nat.mul_pos hd hk
  have hid : 2 * (d : ℝ) * (k : ℝ) * (karlssonG d n k : ℝ) =
      ((n : ℝ) - (r : ℝ)) * ((n : ℝ) + (r : ℝ) + 2 - (d : ℝ) * (k : ℝ)) := by
    have h := karlssonG_closed d n k
    have hR : ((2 * ((d : ℤ) * (k : ℤ)) * karlssonG d n k : ℤ) : ℝ) =
              ((((n : ℤ) - (r : ℤ)) * ((n : ℤ) + (r : ℤ) + 2 - (d : ℤ) * (k : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith
  have hdiff : (karlssonG d n k : ℝ) - (n : ℝ) ^ 2 / (2 * (d : ℝ) * (k : ℝ)) =
      (-((r : ℝ) ^ 2) + ((n : ℝ) - (r : ℝ)) * (2 - (d : ℝ) * (k : ℝ))) / (2 * (d : ℝ) * (k : ℝ)) := by
    field_simp [ne_of_gt h2dk_pos]
    linarith
  rw [hdiff, abs_div, abs_of_pos h2dk_pos, div_le_iff₀ h2dk_pos]
  have h1 : |-(r : ℝ) ^ 2 + ((n : ℝ) - (r : ℝ)) * (2 - (d : ℝ) * (k : ℝ))| ≤
      (r : ℝ) ^ 2 + ((n : ℝ) - (r : ℝ)) * |2 - (d : ℝ) * (k : ℝ)| := by
    calc |-(r : ℝ) ^ 2 + ((n : ℝ) - (r : ℝ)) * (2 - (d : ℝ) * (k : ℝ))|
        ≤ |-(r : ℝ) ^ 2| + |((n : ℝ) - (r : ℝ)) * (2 - (d : ℝ) * (k : ℝ))| := abs_add_le _ _
      _ = (r : ℝ) ^ 2 + ((n : ℝ) - (r : ℝ)) * |2 - (d : ℝ) * (k : ℝ)| := by
          rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by linarith)]
  have h2 : |2 - (d : ℝ) * (k : ℝ)| ≤ 3 * ((d : ℝ) * (k : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  have h3 : (r : ℝ) ^ 2 ≤ (n : ℝ) * ((d : ℝ) * (k : ℝ)) := by nlinarith
  have h4 : ((n : ℝ) - (r : ℝ)) * |2 - (d : ℝ) * (k : ℝ)| ≤ (n : ℝ) * (3 * ((d : ℝ) * (k : ℝ))) := by
    have hnr : 0 ≤ (n : ℝ) - (r : ℝ) := by linarith
    calc ((n : ℝ) - (r : ℝ)) * |2 - (d : ℝ) * (k : ℝ)|
        ≤ ((n : ℝ) - (r : ℝ)) * (3 * ((d : ℝ) * (k : ℝ))) := mul_le_mul_of_nonneg_left h2 hnr
      _ ≤ (n : ℝ) * (3 * ((d : ℝ) * (k : ℝ))) := by nlinarith
  linarith

lemma karlssonG_sq_abs_sub_le (d n k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    |(karlssonG d n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)| ≤
      2 * (n : ℝ) ^ 3 / ((d : ℝ) * (k : ℝ)) + 4 * (n : ℝ) ^ 2 := by
  set g : ℝ := (karlssonG d n k : ℝ)
  set m : ℝ := (n : ℝ) ^ 2 / (2 * (d : ℝ) * (k : ℝ))
  have hm_sq : m ^ 2 = (n : ℝ) ^ 4 / (4 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
    dsimp [m]; ring
  rw [← hm_sq, sq_sub_sq, abs_mul]
  have herr : |g - m| ≤ 2 * (n : ℝ) := karlssonG_abs_sub_le d n k hd hk
  have hm0 : 0 ≤ m := by positivity
  have hsum : |g + m| ≤ 2 * m + 2 * (n : ℝ) := by
    have h2m0 : |2 * m| = 2 * m := abs_of_nonneg (by linarith)
    calc |g + m| = |(g - m) + 2 * m| := by ring_nf
      _ ≤ |g - m| + |2 * m| := abs_add_le _ _
      _ ≤ 2 * (n : ℝ) + 2 * m := by rw [h2m0]; linarith
      _ = 2 * m + 2 * (n : ℝ) := by ring
  have hprod : |g + m| * |g - m| ≤ (2 * m + 2 * (n : ℝ)) * (2 * (n : ℝ)) :=
    mul_le_mul hsum herr (abs_nonneg _) (by positivity)
  have h2m : (2 * m + 2 * (n : ℝ)) * (2 * (n : ℝ)) =
      2 * (n : ℝ) ^ 3 / ((d : ℝ) * (k : ℝ)) + 4 * (n : ℝ) ^ 2 := by
    dsimp [m]
    have hdk : (d : ℝ) * (k : ℝ) ≠ 0 := by positivity
    field_simp [hdk]
    ring
  linarith

lemma harmonic_le_two_sqrt (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have hpos : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by
        have := Real.sqrt_nonneg (n : ℝ); linarith
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        have h3 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        nlinarith
      have hle_sum : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      have h1_le_sq : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity),
          Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]
      have h2_inv : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
        rw [div_le_iff₀ hpos]
        nlinarith
      have h_inv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos h1_le_sq
      linarith
    linarith

lemma hasSum_moebius_div_sq :
    HasSum (fun k : ℕ => (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hmul : LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) 2 *
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 = 1 :=
    ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta : LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLmu : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hzeta] at hmul
    have hpi2 : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 hpi0) (by norm_num)
    apply mul_left_cancel₀ hpi2
    rw [hmul]
    push_cast
    field_simp [hpi0]
  have hsumC : HasSum (LSeries.term (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2)
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [← hLmu]
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hterm : ∀ k : ℕ, LSeries.term (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) 2 k =
      (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [LSeries.term]
    · simp only [LSeries.term, hk, ↓reduceIte]
      have hpow : ((k : ℂ) ^ (2 : ℂ)) = ((k : ℂ) ^ (2 : ℕ)) := by norm_cast
      rw [hpow]
      push_cast
      rfl
  have hsumC' : HasSum (fun k : ℕ => (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ))
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    convert hsumC using 1
    ext k
    exact (hterm k).symm
  exact Complex.hasSum_ofReal.mp hsumC'

lemma tendsto_sum_moebius_div_sq :
    Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  have ht := hasSum_moebius_div_sq.tendsto_sum_nat
  have hshift : Filter.Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)
      Filter.atTop (nhds (6 / Real.pi ^ 2)) :=
    ht.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr (fun n => ?_)
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  simp only [ArithmeticFunction.map_zero, Int.cast_zero, Nat.cast_zero, zero_div, zero_add]
  rfl

lemma sloane_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (a334701 n : ℝ) / ((n : ℝ) ^ 4 / Real.pi ^ 2))
      Filter.atTop (nhds (11 / 12 : ℝ)) := by
  have hmain_tendsto :
      Filter.Tendsto
        (fun n : ℕ => (11 * Real.pi ^ 2 / 72) *
          ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)
        Filter.atTop (nhds (11 / 12 : ℝ)) := by
    have h1 := tendsto_sum_moebius_div_sq.const_mul (11 * Real.pi ^ 2 / 72)
    have hval : (11 * Real.pi ^ 2 / 72) * (6 / Real.pi ^ 2) = (11 / 12 : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rwa [hval] at h1
  have herr_tendsto :
      Filter.Tendsto
        (fun n : ℕ => Real.pi ^ 2 * (12 * (Real.sqrt (n : ℝ))⁻¹ + 16 * ((n : ℝ))⁻¹))
        Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomb := ((hsq.const_mul 12).add (hinv.const_mul 16)).const_mul (Real.pi ^ 2)
    simpa using hcomb
  -- Bound the difference between the actual ratio and the main term for n ≥ 1
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      |(a334701 n : ℝ) / ((n : ℝ) ^ 4 / Real.pi ^ 2) -
        (11 * Real.pi ^ 2 / 72) *
          ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2| ≤
      Real.pi ^ 2 * (12 * (Real.sqrt (n : ℝ))⁻¹ + 16 * ((n : ℝ))⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have ha_eq : (a334701 n : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) *
          ((karlssonG 1 n k : ℝ) ^ 2 - 2 * (karlssonG 2 n k : ℝ) ^ 2 + (karlssonG 3 n k : ℝ) ^ 2) := by
      have h := karlsson_formula n
      have hR : (((a334701 n : ℤ) : ℝ)) =
          (((∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k *
            (karlssonG 1 n k ^ 2 - 2 * karlssonG 2 n k ^ 2 + karlssonG 3 n k ^ 2) : ℤ) : ℝ)) := by
        exact_mod_cast h
      push_cast at hR
      exact hR
    have hsum_err :
        |(a334701 n : ℝ) - (11 / 72 : ℝ) * (n : ℝ) ^ 4 *
          ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2| ≤
        6 * (n : ℝ) ^ 3 * (2 * Real.sqrt (n : ℝ)) + 16 * (n : ℝ) ^ 3 := by
      rw [ha_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.Icc 1 n,
              ((ArithmeticFunction.moebius k : ℝ) *
                ((karlssonG 1 n k : ℝ) ^ 2 - 2 * (karlssonG 2 n k : ℝ) ^ 2 + (karlssonG 3 n k : ℝ) ^ 2) -
              (11 / 72 : ℝ) * (n : ℝ) ^ 4 * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2))|
          ≤ ∑ k ∈ Finset.Icc 1 n,
              |(ArithmeticFunction.moebius k : ℝ) *
                ((karlssonG 1 n k : ℝ) ^ 2 - 2 * (karlssonG 2 n k : ℝ) ^ 2 + (karlssonG 3 n k : ℝ) ^ 2) -
              (11 / 72 : ℝ) * (n : ℝ) ^ 4 * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, (6 * (n : ℝ) ^ 3 / (k : ℝ) + 16 * (n : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            have hfac :
                (ArithmeticFunction.moebius k : ℝ) *
                  ((karlssonG 1 n k : ℝ) ^ 2 - 2 * (karlssonG 2 n k : ℝ) ^ 2 + (karlssonG 3 n k : ℝ) ^ 2) -
                (11 / 72 : ℝ) * (n : ℝ) ^ 4 * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) =
                (ArithmeticFunction.moebius k : ℝ) *
                  (((karlssonG 1 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (1 : ℝ) ^ 2 * (k : ℝ) ^ 2)) -
                   2 * ((karlssonG 2 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (2 : ℝ) ^ 2 * (k : ℝ) ^ 2)) +
                   ((karlssonG 3 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (3 : ℝ) ^ 2 * (k : ℝ) ^ 2))) := by
              field_simp [ne_of_gt hkR]
              ring
            rw [hfac, abs_mul]
            have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
            have he1 := karlssonG_sq_abs_sub_le 1 n k (by omega) hk1
            have he2 := karlssonG_sq_abs_sub_le 2 n k (by omega) hk1
            have he3 := karlssonG_sq_abs_sub_le 3 n k (by omega) hk1
            have htri :
                |((karlssonG 1 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (1 : ℝ) ^ 2 * (k : ℝ) ^ 2)) -
                  2 * ((karlssonG 2 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (2 : ℝ) ^ 2 * (k : ℝ) ^ 2)) +
                  ((karlssonG 3 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (3 : ℝ) ^ 2 * (k : ℝ) ^ 2))| ≤
                6 * (n : ℝ) ^ 3 / (k : ℝ) + 16 * (n : ℝ) ^ 2 := by
              have h1 := abs_add_le
                (((karlssonG 1 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (1 : ℝ) ^ 2 * (k : ℝ) ^ 2)) -
                  2 * ((karlssonG 2 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (2 : ℝ) ^ 2 * (k : ℝ) ^ 2)))
                ((karlssonG 3 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (3 : ℝ) ^ 2 * (k : ℝ) ^ 2))
              have h2 := abs_sub
                ((karlssonG 1 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (1 : ℝ) ^ 2 * (k : ℝ) ^ 2))
                (2 * ((karlssonG 2 n k : ℝ) ^ 2 - (n : ℝ) ^ 4 / (4 * (2 : ℝ) ^ 2 * (k : ℝ) ^ 2)))
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
              have hle3 : 2 * (n : ℝ) ^ 3 / ((3 : ℝ) * (k : ℝ)) ≤ 2 * (n : ℝ) ^ 3 / (k : ℝ) := by
                have : (k : ℝ) ≤ 3 * (k : ℝ) := by linarith
                exact div_le_div_of_nonneg_left (by positivity) hkR this
              have hle2 : 2 * (2 * (n : ℝ) ^ 3 / ((2 : ℝ) * (k : ℝ))) = 2 * (n : ℝ) ^ 3 / (k : ℝ) := by
                field_simp [ne_of_gt hkR]
              have h6 : 6 * (n : ℝ) ^ 3 / (k : ℝ) =
                  2 * (n : ℝ) ^ 3 / (k : ℝ) + 2 * (n : ℝ) ^ 3 / (k : ℝ) + 2 * (n : ℝ) ^ 3 / (k : ℝ) := by
                ring
              simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at he1 he2 he3
              linarith
            calc |(ArithmeticFunction.moebius k : ℝ)| * _
                ≤ 1 * (6 * (n : ℝ) ^ 3 / (k : ℝ) + 16 * (n : ℝ) ^ 2) :=
                  mul_le_mul hmu htri (abs_nonneg _) (by positivity)
              _ = 6 * (n : ℝ) ^ 3 / (k : ℝ) + 16 * (n : ℝ) ^ 2 := one_mul _
        _ = 6 * (n : ℝ) ^ 3 * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) + 16 * (n : ℝ) ^ 3 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
                nsmul_eq_mul, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl; intro k _; ring
            · ring
        _ ≤ 6 * (n : ℝ) ^ 3 * (2 * Real.sqrt (n : ℝ)) + 16 * (n : ℝ) ^ 3 := by
            gcongr
            exact harmonic_le_two_sqrt n
    have hrew : (a334701 n : ℝ) / ((n : ℝ) ^ 4 / Real.pi ^ 2) -
        (11 * Real.pi ^ 2 / 72) *
          ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 =
        (Real.pi ^ 2 / (n : ℝ) ^ 4) *
          ((a334701 n : ℝ) - (11 / 72 : ℝ) * (n : ℝ) ^ 4 *
            ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) := by
      have hn4 : (n : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hnR)
      field_simp [hn4, Real.pi_ne_zero]
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ 2 / (n : ℝ) ^ 4)]
    calc (Real.pi ^ 2 / (n : ℝ) ^ 4) * _
        ≤ (Real.pi ^ 2 / (n : ℝ) ^ 4) * (6 * (n : ℝ) ^ 3 * (2 * Real.sqrt (n : ℝ)) + 16 * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_err (by positivity)
      _ = Real.pi ^ 2 * (12 * (Real.sqrt (n : ℝ))⁻¹ + 16 * ((n : ℝ))⁻¹) := by
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnR)
          have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnR)
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR
          field_simp [hn_ne, hsq_ne]
          nlinarith
  have hdiff_zero :
      Filter.Tendsto
        (fun n : ℕ => (a334701 n : ℝ) / ((n : ℝ) ^ 4 / Real.pi ^ 2) -
          (11 * Real.pi ^ 2 / 72) *
            ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)
        Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound herr_tendsto
  have hsum := hdiff_zero.add hmain_tendsto
  simpa only [sub_add_cancel, zero_add] using hsum

end OMA.P_oeis_a334701

theorem OMA.solution : type_of% @OMA.S_oeis_a334701.main :=
  ⟨OMA.P_oeis_a334701.karlsson_formula,
   OMA.P_oeis_a334701.zabolotskii,
   OMA.P_oeis_a334701.sloane_asymptotic⟩
