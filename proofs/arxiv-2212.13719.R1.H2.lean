import OMAReductions.R_arxiv_2212_13719_R1
import Mathlib

-- Step arxiv-2212.13719.R1.H2: Asymptotic lower-bound edge-labelings for all k ≥ 1
-- Following Mubayi-Suk / Conjecture 13 (arXiv:2212.13719, Propositions for odd & even k).
-- Credit: @PhantasticUniverse

namespace Arxiv221213719H2

open OMA.S_arxiv_2212_13719

/-! ### 1. Elementary triple-counting & sum identities -/

private def allTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

private def badTriples {n k : ℕ} (l : Edge n → Fin k) : Finset (Fin n × Fin n × Fin n) :=
  (allTriples n).filter fun t =>
    ∀ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2), ¬ l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩

private lemma six_mul_sum_mid (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, j * (n - 1 - j) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero]
      have hsplit : ∑ j ∈ Finset.range (n + 1), j * (n + 1 - j) =
          (∑ j ∈ Finset.range (n + 1), j * (n - j)) + ∑ j ∈ Finset.range (n + 1), j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : n + 1 - j = (n - j) + 1 := by omega
        rw [this, mul_add, mul_one]
      have htri : 2 * ∑ j ∈ Finset.range (n + 1), j = (n + 1) * n := by
        have := Finset.sum_range_id_mul_two (n + 1)
        simp only [Nat.add_sub_cancel] at this
        linarith
      rw [hsplit, mul_add]
      have ih' : 6 * ∑ j ∈ Finset.range (n + 1), j * (n - j) = (n + 1) * n * (n - 1) := by
        simpa using ih
      rw [ih']
      have h6 : 6 * ∑ j ∈ Finset.range (n + 1), j = 3 * ((n + 1) * n) := by omega
      rw [h6]
      cases n with
      | zero => simp
      | succ n' =>
        change (n' + 1 + 1) * (n' + 1) * n' + 3 * ((n' + 1 + 1) * (n' + 1)) =
          (n' + 1 + 2) * (n' + 1 + 1) * (n' + 1)
        ring

private lemma six_mul_sum_x_sub (N : ℕ) :
    6 * ∑ x ∈ Finset.range N, x * (N - x) ≤ N ^ 3 := by
  cases N with
  | zero => simp
  | succ N =>
    have hsplit : ∑ x ∈ Finset.range (N + 1), x * (N + 1 - x) =
        (∑ x ∈ Finset.range (N + 1), x * (N - x)) + ∑ x ∈ Finset.range (N + 1), x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have : N + 1 - x = (N - x) + 1 := by omega
      rw [this, mul_add, mul_one]
    have h1 := six_mul_sum_mid (N + 1)
    simp only [Nat.add_sub_cancel] at h1
    have h2 : 2 * ∑ x ∈ Finset.range (N + 1), x = (N + 1) * N := by
      have := Finset.sum_range_id_mul_two (N + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    rw [hsplit, mul_add, h1]
    have h6 : 6 * ∑ x ∈ Finset.range (N + 1), x = 3 * ((N + 1) * N) := by omega
    rw [h6]
    cases N with
    | zero => norm_num
    | succ N' =>
      change (N' + 1 + 1) * (N' + 1) * N' + 3 * ((N' + 1 + 1) * (N' + 1)) ≤ (N' + 1 + 1) ^ 3
      nlinarith

private lemma six_mul_card_allTriples (n : ℕ) :
    6 * (allTriples n).card = n * (n - 1) * (n - 2) := by
  have hcard : (allTriples n).card = ∑ j : Fin n, j.1 * (n - 1 - j.1) := by
    have hfiber : (allTriples n).card =
        ∑ j : Fin n, ((allTriples n).filter (fun t => t.2.1 = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun t _ ha hb => hab (ha.symm.trans hb)
    rw [hfiber]
    refine Finset.sum_congr rfl fun j _ => ?_
    let L : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u < j)
    let R : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => j < w)
    have hbij : ((allTriples n).filter (fun t => t.2.1 = j)).card = (L ×ˢ R).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        simp only [allTriples, L, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product] at ht ⊢
        rcases ht with ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter] at ht₁ ht₂
        obtain ⟨h1, h3⟩ := Prod.mk.inj heq
        have h2 : t₁.2.1 = t₂.2.1 := ht₁.2.trans ht₂.2.symm
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro p hp
        simp only [L, R, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.1, j, p.2), by simp [allTriples, hp.1, hp.2], rfl⟩
    rw [hbij, Finset.card_product]
    have hL : L.card = j.1 := by
      have : L.card = (Finset.range j.1).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr (Fin.lt_def.mp hu)
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩, rfl⟩
      rw [this, Finset.card_range]
    have hR : R.card = n - 1 - j.1 := by
      have : R.card = (Finset.range (n - 1 - j.1)).card := by
        refine Finset.card_bij (fun w _ => w.1 - j.1 - 1) ?_ ?_ ?_
        · intro w hw
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have : j.1 < w.1 := Fin.lt_def.mp hw
          exact Finset.mem_range.mpr (by omega)
        · intro w₁ hw₁ w₂ hw₂ h
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          have : j.1 < w₁.1 := Fin.lt_def.mp hw₁
          have : j.1 < w₂.1 := Fin.lt_def.mp hw₂
          exact Fin.ext (by omega)
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨⟨j.1 + 1 + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, ?_⟩
          dsimp; omega
      rw [this, Finset.card_range]
    rw [hL, hR]
  rw [hcard, Fin.sum_univ_eq_sum_range (fun j => j * (n - 1 - j))]
  exact six_mul_sum_mid n

private lemma good_add_bad {n k : ℕ} (l : Edge n → Fin k) :
    (goodTriples l).ncard + (badTriples l).card = (allTriples n).card := by
  let Gf : Finset (Fin n × Fin n × Fin n) :=
    (allTriples n).filter fun t =>
      ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2), l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩
  have hcoe : (Gf : Set (Fin n × Fin n × Fin n)) = goodTriples l := by
    ext t
    simp only [Gf, allTriples, goodTriples, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h₁, h₂, hlt⟩; exact ⟨⟨h₁, h₂⟩, h₁, h₂, hlt⟩
  rw [← hcoe, Set.ncard_coe_finset]
  have hpart := Finset.card_filter_add_card_filter_not (s := allTriples n)
    (p := fun t => ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2),
      l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩)
  have hbad : (allTriples n).filter (fun t => ¬ ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2),
      l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩) = badTriples l := by
    ext t; simp [badTriples]
  rw [hbad] at hpart
  exact hpart

/-! ### 2. Odd `k = 2 * t - 1` construction -/

private lemma solve_odd (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin (2 * t - 1),
      1 - 1 / (((2 * t - 1 + 1) ^ 2 / 4 : ℕ) : ℝ) - ε <
        6 * ((goodTriples l).ncard : ℝ) / (n : ℝ) ^ 3 := by
  have hD : (2 * t - 1 + 1) ^ 2 / 4 = t ^ 2 := by
    have : 2 * t - 1 + 1 = 2 * t := by omega
    rw [this, mul_pow]
    have : 2 ^ 2 * t ^ 2 = 4 * t ^ 2 := by norm_num
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [hD]
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε + 3)
  have hm3 : 3 ≤ m := by
    have : (3 : ℝ) < m := by linarith [div_pos (show (0 : ℝ) < 3 by norm_num) hε]
    exact_mod_cast this.le
  let n := t * m
  have hn_pos : 0 < n := Nat.mul_pos (by omega) (by omega)
  let l : Edge n → Fin (2 * t - 1) := fun e =>
    ⟨e.1.1.1 / m + e.1.2.1 / m, by
      have h1 : e.1.1.1 / m < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact e.1.1.2
      have h2 : e.1.2.1 / m < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact e.1.2.2
      omega⟩
  refine ⟨n, hn_pos, l, ?_⟩
  -- Every bad triple has all 3 vertices in the same block `u / m = v / m = w / m`
  have hbad_same : ∀ x ∈ badTriples l, x.1.1 / m = x.2.1.1 / m ∧ x.2.1.1 / m = x.2.2.1 / m := by
    intro x hx
    simp only [badTriples, allTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨h1, h2⟩, hnot⟩
    have hge := hnot h1 h2
    simp only [l, Fin.lt_def, not_lt] at hge
    have hm1 : x.1.1 / m ≤ x.2.1.1 / m := Nat.div_le_div_right (le_of_lt h1)
    have hm2 : x.2.1.1 / m ≤ x.2.2.1 / m := Nat.div_le_div_right (le_of_lt h2)
    omega
  have hbad_card : (badTriples l).card ≤ t * (allTriples m).card := by
    have hinj : (badTriples l).card ≤ ((Finset.univ : Finset (Fin t)) ×ˢ allTriples m).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (⟨x.1.1 / m, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact x.1.2⟩,
          (⟨x.1.1 % m, Nat.mod_lt _ (by omega)⟩,
           ⟨x.2.1.1 % m, Nat.mod_lt _ (by omega)⟩,
           ⟨x.2.2.1 % m, Nat.mod_lt _ (by omega)⟩))) ?_ ?_
      · intro x hx
        have hsame := hbad_same x hx
        simp only [Finset.mem_coe, badTriples, allTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨h1, h2⟩, _⟩
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
          allTriples, Finset.mem_filter, Fin.lt_def]
        have hd1 := Nat.div_add_mod x.1.1 m
        have hd2 := Nat.div_add_mod x.2.1.1 m
        have hd3 := Nat.div_add_mod x.2.2.1 m
        rw [hsame.1] at hd1; rw [← hsame.2] at hd3
        exact ⟨by omega, by omega⟩
      · intro x hx y hy hxy
        have hsx := hbad_same x hx
        have hsy := hbad_same y hy
        have hblk : x.1.1 / m = y.1.1 / m := congrArg (fun p => p.1.1) hxy
        have hm1 : x.1.1 % m = y.1.1 % m := congrArg (fun p => p.2.1.1) hxy
        have hm2 : x.2.1.1 % m = y.2.1.1 % m := congrArg (fun p => p.2.2.1.1) hxy
        have hm3 : x.2.2.1 % m = y.2.2.1 % m := congrArg (fun p => p.2.2.2.1) hxy
        have e1 : x.1 = y.1 := Fin.ext (by
          have h1 := Nat.div_add_mod x.1.1 m; have h2 := Nat.div_add_mod y.1.1 m
          rw [hblk, hm1] at h1; exact h1.symm.trans h2)
        have e2 : x.2.1 = y.2.1 := Fin.ext (by
          have h1 := Nat.div_add_mod x.2.1.1 m; have h2 := Nat.div_add_mod y.2.1.1 m
          rw [← hsx.1, hblk, hsy.1, hm2] at h1; exact h1.symm.trans h2)
        have e3 : x.2.2 = y.2.2 := Fin.ext (by
          have h1 := Nat.div_add_mod x.2.2.1 m; have h2 := Nat.div_add_mod y.2.2.1 m
          rw [← hsx.2, ← hsx.1, hblk, hsy.1, hsy.2, hm3] at h1; exact h1.symm.trans h2)
        exact Prod.ext e1 (Prod.ext e2 e3)
    simpa [Finset.card_product] using hinj
  have h6bad : 6 * (badTriples l).card ≤ t * m ^ 3 := by
    calc 6 * (badTriples l).card ≤ 6 * (t * (allTriples m).card) := Nat.mul_le_mul_left 6 hbad_card
      _ = t * (6 * (allTriples m).card) := by ring
      _ = t * (m * (m - 1) * (m - 2)) := by rw [six_mul_card_allTriples]
      _ ≤ t * m ^ 3 := by
        apply Nat.mul_le_mul_left
        have : m * (m - 1) * (m - 2) ≤ m * m * m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.sub_le m 1)) (Nat.sub_le m 2)
        simpa [pow_succ, pow_zero, mul_assoc] using this
  have h6good_nat : 6 * (goodTriples l).ncard + 6 * (badTriples l).card = n * (n - 1) * (n - 2) := by
    rw [← mul_add, good_add_bad, six_mul_card_allTriples]
  have h6goodR : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) - (t : ℝ) * (m : ℝ) ^ 3 ≤
      6 * ((goodTriples l).ncard : ℝ) := by
    have h1 : (6 * (goodTriples l).ncard : ℝ) + (6 * (badTriples l).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hn2 : 2 ≤ n := by
        have hm2 : 2 ≤ m := by omega
        exact le_trans hm2 (Nat.le_mul_of_pos_left m ht)
      have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2]
        push_cast; ring
      rw [← hcast, ← h6good_nat]; push_cast; ring
    have h2 : (6 * (badTriples l).card : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ 3 := by exact_mod_cast h6bad
    linarith
  have hnR : (n : ℝ) = (t : ℝ) * (m : ℝ) := by push_cast [n]; rfl
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [lt_div_iff₀ hn3pos]
  have h3lt : (3 : ℝ) < ε * (m : ℝ) := by
    have : 3 / ε < (m : ℝ) := by linarith
    have hlt := (div_lt_iff₀ hε).mp this
    linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hstep : (1 - 1 / ((t ^ 2 : ℕ) : ℝ) - ε) * (n : ℝ) ^ 3 <
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) - (t : ℝ) * (m : ℝ) ^ 3 := by
    rw [hnR]
    push_cast
    have hinv : 1 / (t : ℝ) ^ 2 * ((t : ℝ) * (m : ℝ)) ^ 3 = (t : ℝ) * (m : ℝ) ^ 3 := by
      field_simp
    have hmain : (1 - 1 / (t : ℝ) ^ 2 - ε) * ((t : ℝ) * (m : ℝ)) ^ 3 =
        (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - (t : ℝ) * (m : ℝ) ^ 3 - ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
      calc (1 - 1 / (t : ℝ) ^ 2 - ε) * ((t : ℝ) * (m : ℝ)) ^ 3
          = ((t : ℝ) * (m : ℝ)) ^ 3 - 1 / (t : ℝ) ^ 2 * ((t : ℝ) * (m : ℝ)) ^ 3 -
            ε * ((t : ℝ) * (m : ℝ)) ^ 3 := by ring
        _ = (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - (t : ℝ) * (m : ℝ) ^ 3 - ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
            rw [hinv]; ring
    rw [hmain]
    have hdiff : (t : ℝ) * (m : ℝ) * ((t : ℝ) * (m : ℝ) - 1) * ((t : ℝ) * (m : ℝ) - 2) =
        (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 + 2 * (t : ℝ) * (m : ℝ) := by ring
    rw [hdiff]
    have h3 : 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 < ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
      have h1 : 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 3 * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        have htm2 : (0 : ℝ) ≤ (t : ℝ) ^ 2 * (m : ℝ) ^ 2 := by positivity
        nlinarith
      have h2 : 3 * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 < (ε * (m : ℝ)) * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        have htm : (0 : ℝ) < (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by positivity
        nlinarith
      nlinarith
    nlinarith
  linarith

/-! ### 3. Even `k = 2 * t` construction (common refinement of `t` and `t + 1` intervals) -/

private def cWeight (t i : ℕ) : ℕ :=
  if i < 2 * t then (if i % 2 = 0 then t - i / 2 else i / 2 + 1) else 0

private def cPrev (t i : ℕ) : ℕ := if i = 0 then 0 else cWeight t (i - 1)
private def cNext (t i : ℕ) : ℕ := cWeight t (i + 1)

private lemma cWeight_pos {t i : ℕ} (hi : i < 2 * t) : 1 ≤ cWeight t i := by
  unfold cWeight; simp only [hi, ↓reduceIte]; split_ifs <;> omega

private lemma cWeight_le {t i : ℕ} : cWeight t i ≤ t := by
  unfold cWeight; split_ifs <;> omega

private lemma sum_range_two_mul (f : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t), f i = ∑ r ∈ Finset.range t, (f (2 * r) + f (2 * r + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private lemma sum_cWeight (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t), cWeight t i = t * (t + 1) := by
  rw [sum_range_two_mul]
  have hterm : ∀ r ∈ Finset.range t, cWeight t (2 * r) + cWeight t (2 * r + 1) = t + 1 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold cWeight
    have h1 : 2 * r < 2 * t := by omega
    have h2 : 2 * r + 1 < 2 * t := by omega
    have hm1 : (2 * r) % 2 = 0 := by omega
    have hm2 : (2 * r + 1) % 2 ≠ 0 := by omega
    simp only [h1, h2, hm1, hm2, ↓reduceIte]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma sum_cTriple (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t),
      (cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) =
      t ^ 2 * (t + 1) ^ 2 := by
  rw [sum_range_two_mul]
  have hterm : ∀ r ∈ Finset.range t,
      (cPrev t (2 * r) + cWeight t (2 * r)) * cWeight t (2 * r) * (cWeight t (2 * r) + cNext t (2 * r)) +
      (cPrev t (2 * r + 1) + cWeight t (2 * r + 1)) * cWeight t (2 * r + 1) *
        (cWeight t (2 * r + 1) + cNext t (2 * r + 1)) =
      t * (t + 1) * (t + 1) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hev : cWeight t (2 * r) = t - r := by
      unfold cWeight
      have h1 : 2 * r < 2 * t := by omega
      have h2 : (2 * r) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    have hodd : cWeight t (2 * r + 1) = r + 1 := by
      unfold cWeight
      have h1 : 2 * r + 1 < 2 * t := by omega
      have h2 : (2 * r + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    have hprev_ev : cPrev t (2 * r) = r := by
      unfold cPrev
      cases r with
      | zero => simp
      | succ r' =>
        have hne : 2 * (r' + 1) ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        unfold cWeight
        have h1 : 2 * (r' + 1) - 1 < 2 * t := by omega
        have h2 : (2 * (r' + 1) - 1) % 2 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte]; omega
    have hnext_ev : cNext t (2 * r) = r + 1 := hodd
    have hprev_odd : cPrev t (2 * r + 1) = t - r := by
      unfold cPrev
      have hne : 2 * r + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      exact hev
    have hnext_odd : cNext t (2 * r + 1) = t - (r + 1) := by
      unfold cNext cWeight
      by_cases hlast : r + 1 < t
      · have h1 : 2 * r + 1 + 1 < 2 * t := by omega
        have h2 : (2 * r + 1 + 1) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      · have h1 : ¬ (2 * r + 1 + 1 < 2 * t) := by omega
        simp only [h1, ↓reduceIte]; omega
    rw [hev, hodd, hprev_ev, hnext_ev, hprev_odd, hnext_odd]
    have h1 : r + (t - r) = t := by omega
    have h2 : t - r + (r + 1) = t + 1 := by omega
    have h3 : r + 1 + (t - (r + 1)) = t := by omega
    rw [h1, h2, h3]
    zify [show r ≤ t by omega]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma even_asymp_step (t m : ℕ) (ht : 1 ≤ t) (hm3 : 3 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hmlt : 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 < ε * (m : ℝ)) :
    let n : ℝ := (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)
    (1 - 1 / ((t * (t + 1) : ℕ) : ℝ) - ε) * n ^ 3 <
      n * (n - 1) * (n - 2) -
      ((t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
       24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) := by
  intro n
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  push_cast
  have hinv : 1 / ((t : ℝ) * ((t : ℝ) + 1)) * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 =
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
    field_simp
  have hmain : (1 - 1 / ((t : ℝ) * ((t : ℝ) + 1)) - ε) * n ^ 3 =
      (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 -
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 -
      ε * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 := by
    simp only [n]
    calc _ = ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 -
          1 / ((t : ℝ) * ((t : ℝ) + 1)) * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 -
          ε * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 := by ring
      _ = _ := by rw [hinv]; ring
  have hdiff : n * (n - 1) * (n - 2) =
      (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 -
      3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 +
      2 * (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by simp only [n]; ring
  rw [hmain, hdiff]
  have h1le_t : (1 : ℝ) ≤ (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ ht1
    have h2 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h1 : (24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) * (m : ℝ) ^ 2 <
      (ε * (m : ℝ)) * (m : ℝ) ^ 2 := mul_lt_mul_of_pos_right hmlt hm2pos
  have h2 : ε * (m : ℝ) ^ 3 ≤ ε * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 := by
    have hpos : (0 : ℝ) ≤ ε * (m : ℝ) ^ 3 := by positivity
    nlinarith only [h1le_t, hpos]
  have hpos_lin : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by positivity
  linarith

private lemma solve_even (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin (2 * t),
      1 - 1 / (((2 * t + 1) ^ 2 / 4 : ℕ) : ℝ) - ε <
        6 * ((goodTriples l).ncard : ℝ) / (n : ℝ) ^ 3 := by
  have hD : (2 * t + 1) ^ 2 / 4 = t * (t + 1) := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]; omega
  rw [hD]
  -- Choose `m` large enough so all `O(1/m)` error terms are `< ε`
  obtain ⟨m, hm⟩ := exists_nat_gt ((24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) / ε + 3)
  have hm3 : 3 ≤ m := by
    have hnum : (0 : ℝ) < 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) < t := by exact_mod_cast ht
      positivity
    have : (3 : ℝ) < m := by linarith [div_pos hnum hε]
    exact_mod_cast this.le
  let n := t * (t + 1) * m
  have hn_pos : 0 < n := by
    have : 0 < t * (t + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos this (by omega)
  let bStart (i : ℕ) : ℕ := (∑ j ∈ Finset.range i, cWeight t j) * m
  have hbStart_zero : bStart 0 = 0 := by simp [bStart]
  have hbStart_end : bStart (2 * t) = n := by simp [bStart, sum_cWeight, n]
  have hbStart_succ (i : ℕ) : bStart (i + 1) = bStart i + cWeight t i * m := by
    simp [bStart, Finset.sum_range_succ, add_mul]
  have hbStart_mono : Monotone bStart := monotone_nat_of_le_succ fun i => by
    rw [hbStart_succ]; omega
  have hbStart_strict : ∀ {i j : ℕ}, i < j → j ≤ 2 * t → bStart i < bStart j := by
    intro i j hij hj
    have h1 : bStart i < bStart (i + 1) := by
      rw [hbStart_succ]
      have hc := cWeight_pos (t := t) (i := i) (by omega)
      nlinarith
    exact lt_of_lt_of_le h1 (hbStart_mono (by omega))
  -- Block index `blk u : Fin (2 * t)` and offset `off u`
  have hex_blk : ∀ u : Fin n, ∃ i : ℕ, u.1 < bStart (i + 1) := fun u =>
    ⟨2 * t - 1, by rw [show 2 * t - 1 + 1 = 2 * t by omega, hbStart_end]; exact u.2⟩
  let blk (u : Fin n) : Fin (2 * t) :=
    ⟨Nat.find (hex_blk u), by
      by_contra hge
      have h1 : 2 * t - 1 < Nat.find (hex_blk u) := by omega
      have hnot := Nat.find_min (hex_blk u) h1
      rw [show 2 * t - 1 + 1 = 2 * t by omega, hbStart_end] at hnot
      exact hnot u.2⟩
  have hblk_lt (u : Fin n) : u.1 < bStart ((blk u).1 + 1) := Nat.find_spec (hex_blk u)
  have hblk_le (u : Fin n) : bStart (blk u).1 ≤ u.1 := by
    cases hb : (blk u).1 with
    | zero => rw [hbStart_zero]; exact Nat.zero_le _
    | succ i =>
      have hnot := Nat.find_min (hex_blk u) (show i < (blk u).1 by omega)
      omega
  have hblk_unique : ∀ (u : Fin n) (i : ℕ), bStart i ≤ u.1 → u.1 < bStart (i + 1) → (blk u).1 = i := by
    intro u i h1 h2
    have hle : (blk u).1 ≤ i := Nat.find_min' (hex_blk u) h2
    by_contra hne
    have hlt : (blk u).1 + 1 ≤ i := by omega
    have := hbStart_mono hlt
    have := hblk_lt u
    omega
  have hblk_mono : Monotone blk := by
    intro u v huv
    by_contra hgt
    rw [Fin.le_def] at hgt
    have hlt : (blk v).1 + 1 ≤ (blk u).1 := by omega
    have := hbStart_mono hlt
    have := hblk_lt v
    have := hblk_le u
    have : u.1 ≤ v.1 := huv
    omega
  let off (u : Fin n) : ℕ := u.1 - bStart (blk u).1
  have hoff_lt (u : Fin n) : off u < cWeight t (blk u).1 * m := by
    dsimp only [off]; have := hblk_le u; have := hblk_lt u; rw [hbStart_succ] at this; omega
  -- Define the edge labeling `l : Edge n → Fin (2 * t)`
  let l : Edge n → Fin (2 * t) := fun e =>
    let u := e.1.1; let v := e.1.2
    let iu := (blk u).1; let iv := (blk v).1
    if hne1 : iu = iv then blk u
    else if hne2 : iu + 1 = iv then
      if off u * cWeight t iv + off v * cWeight t iu < cWeight t iu * cWeight t iv * m
      then blk u else blk v
    else ⟨iu + 1, by
      have h1 := (blk v).2
      have h2 : (blk u).1 ≤ (blk v).1 := hblk_mono (le_of_lt e.2)
      dsimp only [iu, iv] at hne1 hne2 ⊢
      omega⟩
  refine ⟨n, hn_pos, l, ?_⟩
  -- Monotonicity of `l` relative to `blk`: `blk u ≤ l(u, v) ≤ blk v`
  have hl_bounds : ∀ e : Edge n, (blk e.1.1).1 ≤ (l e).1 ∧ (l e).1 ≤ (blk e.1.2).1 := by
    intro e
    have hle : (blk e.1.1).1 ≤ (blk e.1.2).1 := hblk_mono (le_of_lt e.2)
    simp only [l]
    split_ifs <;> (try dsimp only) <;> omega
  -- If `l(u, v) = blk v`, then `blk u = blk v` or `blk u + 1 = blk v`
  have hleft_cases : ∀ (u v : Fin n) (h : u < v), l ⟨(u, v), h⟩ = blk v →
      ((blk u).1 = (blk v).1 ∧ off u < off v) ∨
      ((blk u).1 + 1 = (blk v).1 ∧
        cWeight t (blk u).1 * cWeight t (blk v).1 * m ≤
          off u * cWeight t (blk v).1 + off v * cWeight t (blk u).1) := by
    intro u v h hlv
    have hle : (blk u).1 ≤ (blk v).1 := hblk_mono (le_of_lt h)
    have hv_val : (l ⟨(u, v), h⟩).1 = (blk v).1 := congrArg Fin.val hlv
    simp only [l] at hv_val
    split_ifs at hv_val with h1 h2 h3
    · left
      have hu1 := hblk_le u; have hv1 := hblk_le v
      rw [h1] at hu1
      have huv : u.1 < v.1 := h
      exact ⟨h1, by simp only [off, h1]; omega⟩
    · omega
    · right; exact ⟨h2, by omega⟩
    · dsimp only at hv_val; omega
  -- If `l(v, w) = blk v`, then `blk w = blk v` or `blk v + 1 = blk w`
  have hright_cases : ∀ (v w : Fin n) (h : v < w), l ⟨(v, w), h⟩ = blk v →
      ((blk w).1 = (blk v).1 ∧ off v < off w) ∨
      ((blk v).1 + 1 = (blk w).1 ∧
        off v * cWeight t (blk w).1 + off w * cWeight t (blk v).1 <
          cWeight t (blk v).1 * cWeight t (blk w).1 * m) := by
    intro v w h hlv
    have hle : (blk v).1 ≤ (blk w).1 := hblk_mono (le_of_lt h)
    have hv_val : (l ⟨(v, w), h⟩).1 = (blk v).1 := congrArg Fin.val hlv
    simp only [l] at hv_val
    split_ifs at hv_val with h1 h2 h3
    · left
      have hv1 := hblk_le v; have hw1 := hblk_le w
      rw [h1] at hv1
      have hvw : v.1 < w.1 := h
      exact ⟨h1.symm, by simp only [off, h1]; omega⟩
    · right; exact ⟨h2, h3⟩
    · omega
    · dsimp only at hv_val; omega
  -- Bound `(badTriples l).card` by summing `leftBad v * rightBad v` over `v : Fin n`
  let leftBad (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun u => ∃ h : u < v, l ⟨(u, v), h⟩ = blk v
  let rightBad (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w => ∃ h : v < w, l ⟨(v, w), h⟩ = blk v
  have hbad_le_sum : (badTriples l).card ≤ ∑ v : Fin n, (leftBad v).card * (rightBad v).card := by
    have hfiber : (badTriples l).card =
        ∑ v : Fin n, ((badTriples l).filter (fun x => x.2.1 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun x _ ha hb => hab (ha.symm.trans hb)
    rw [hfiber]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.2)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, badTriples, allTriples, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨⟨⟨h1, h2⟩, hnot⟩, rfl⟩
      have hge : (l ⟨(x.2.1, x.2.2), h2⟩).1 ≤ (l ⟨(x.1, x.2.1), h1⟩).1 :=
        not_lt.mp (hnot h1 h2)
      have hb1 := (hl_bounds ⟨(x.1, x.2.1), h1⟩).2
      have hb2 := (hl_bounds ⟨(x.2.1, x.2.2), h2⟩).1
      dsimp only at hb1 hb2
      have heq1 : l ⟨(x.1, x.2.1), h1⟩ = blk x.2.1 := Fin.ext (by omega)
      have heq2 : l ⟨(x.2.1, x.2.2), h2⟩ = blk x.2.1 := Fin.ext (by omega)
      simp only [Finset.mem_coe, Finset.mem_product, leftBad, rightBad, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      obtain ⟨h1, h3⟩ := Prod.mk.inj hxy
      exact Prod.ext h1 (Prod.ext (hx.2.trans hy.2.symm) h3)
  -- Real upper bounds on `(leftBad v).card` and `(rightBad v).card`
  have hleft_bound : ∀ v : Fin n,
      ((leftBad v).card : ℝ) ≤
        (off v : ℝ) * ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) / (cWeight t (blk v).1 : ℝ) + 1 := by
    intro v
    set i := (blk v).1
    set x := off v
    have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
    have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
    let L1 : Finset (Fin n) := (leftBad v).filter (fun u => (blk u).1 = i)
    let L2 : Finset (Fin n) := (leftBad v).filter (fun u => (blk u).1 ≠ i)
    have hcard_split : (leftBad v).card = L1.card + L2.card :=
      (Finset.card_filter_add_card_filter_not (s := leftBad v) (p := fun u => (blk u).1 = i)).symm
    have hL1 : L1.card ≤ x := by
      have hinj : L1.card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun u => off u) ?_ ?_
        · intro u hu
          simp only [L1, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨⟨huv, hlv⟩, hbi⟩ := hu
          rcases hleft_cases u v huv hlv with ⟨_, hlt⟩ | ⟨hnext, _⟩
          · exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
          · omega
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [L1, Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
          have h1 := hblk_le u₁; have h2 := hblk_le u₂
          rw [hu₁.2] at h1; rw [hu₂.2] at h2
          exact Fin.ext (by simp only [off, hu₁.2, hu₂.2] at heq; omega)
      simpa using hinj
    have hL2 : (L2.card : ℝ) ≤ (x : ℝ) * (cPrev t i : ℝ) / (cWeight t i : ℝ) + 1 := by
      by_cases hi0 : i = 0
      · have hL2_empty : L2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [L2, leftBad, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨⟨huv, hlv⟩, hne⟩ := hu
          rcases hleft_cases u v huv hlv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        rw [hL2_empty, Finset.card_empty]; simp; positivity
      · have hprev_eq : cPrev t i = cWeight t (i - 1) := by simp [cPrev, hi0]
        -- Map `u ∈ L2` to `cWeight t (i - 1) * m - 1 - off u` which is `≤ x * cWeight t (i - 1) / cWeight t i`!
        let bound := x * cWeight t (i - 1) / cWeight t i + 1
        have hL2_nat : L2.card ≤ bound := by
          have hinj : L2.card ≤ (Finset.range bound).card := by
            refine Finset.card_le_card_of_injOn (fun u => cWeight t (i - 1) * m - 1 - off u) ?_ ?_
            · intro u hu
              simp only [L2, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              obtain ⟨⟨huv, hlv⟩, hne⟩ := hu
              rcases hleft_cases u v huv hlv with ⟨h1, _⟩ | ⟨h2, hineq⟩
              · exact absurd h1 hne
              · have hu_blk : (blk u).1 = i - 1 := by omega
                rw [hu_blk] at hineq
                have hoff_u := hoff_lt u; rw [hu_blk] at hoff_u
                have hle_div : cWeight t (i - 1) * m - 1 - off u ≤ x * cWeight t (i - 1) / cWeight t i := by
                  rw [Nat.le_div_iff_mul_le (by omega : 0 < cWeight t i)]
                  have : (cWeight t (i - 1) * m - off u) * cWeight t i ≤ x * cWeight t (i - 1) := by
                    have hsub : (cWeight t (i - 1) * m - off u) * cWeight t i + off u * cWeight t i =
                        cWeight t (i - 1) * cWeight t i * m := by
                      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hoff_u)]; ring
                    have hineq' : cWeight t (i - 1) * cWeight t i * m ≤ off u * cWeight t i + x * cWeight t (i - 1) := hineq
                    omega
                  have hle1 : cWeight t (i - 1) * m - 1 - off u ≤ cWeight t (i - 1) * m - off u := by omega
                  exact le_trans (Nat.mul_le_mul_right _ hle1) this
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro u₁ hu₁ u₂ hu₂ heq
              simp only [L2, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              have hb1 : (blk u₁).1 = i - 1 := by
                rcases hleft_cases u₁ v hu₁.1.1 hu₁.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hu₁.2
                · omega
              have hb2 : (blk u₂).1 = i - 1 := by
                rcases hleft_cases u₂ v hu₂.1.1 hu₂.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hu₂.2
                · omega
              have ho1 := hoff_lt u₁; rw [hb1] at ho1
              have ho2 := hoff_lt u₂; rw [hb2] at ho2
              dsimp only at heq
              have hoeq : off u₁ = off u₂ := by omega
              have h1 := hblk_le u₁; have h2 := hblk_le u₂
              rw [hb1] at h1; rw [hb2] at h2
              exact Fin.ext (by simp only [off, hb1, hb2] at hoeq; omega)
          simpa using hinj
        have hdivR : ((x * cWeight t (i - 1) / cWeight t i : ℕ) : ℝ) ≤
            (x : ℝ) * (cWeight t (i - 1) : ℝ) / (cWeight t i : ℝ) := by
          rw [le_div_iff₀ hciR]
          exact_mod_cast Nat.div_mul_le_self (x * cWeight t (i - 1)) (cWeight t i)
        have hL2R : (L2.card : ℝ) ≤ ((x * cWeight t (i - 1) / cWeight t i : ℕ) : ℝ) + 1 := by
          exact_mod_cast hL2_nat
        rw [hprev_eq]; linarith
    have hL1R : (L1.card : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL1
    have hsplitR : ((leftBad v).card : ℝ) = (L1.card : ℝ) + (L2.card : ℝ) := by
      exact_mod_cast hcard_split
    have hrew : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) =
        (x : ℝ) + (x : ℝ) * (cPrev t i : ℝ) / (cWeight t i : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hright_bound : ∀ v : Fin n,
      ((rightBad v).card : ℝ) ≤
        ((cWeight t (blk v).1 * m - off v : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) / (cWeight t (blk v).1 : ℝ) + 1 := by
    intro v
    set i := (blk v).1
    set x := off v
    set y := cWeight t i * m - x
    have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
    have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
    let R1 : Finset (Fin n) := (rightBad v).filter (fun w => (blk w).1 = i)
    let R2 : Finset (Fin n) := (rightBad v).filter (fun w => (blk w).1 ≠ i)
    have hcard_split : (rightBad v).card = R1.card + R2.card :=
      (Finset.card_filter_add_card_filter_not (s := rightBad v) (p := fun w => (blk w).1 = i)).symm
    have hR1 : R1.card ≤ y := by
      have hinj : R1.card ≤ (Finset.range y).card := by
        refine Finset.card_le_card_of_injOn (fun w => off w - x) ?_ ?_
        · intro w hw
          simp only [R1, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hvw, hlv⟩, hbi⟩ := hw
          have how := hoff_lt w; rw [hbi] at how
          rcases hright_cases v w hvw hlv with ⟨_, hlt⟩ | ⟨hnext, _⟩
          · dsimp only; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · omega
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [R1, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          have hlt1 : x < off w₁ := by
            rcases hright_cases v w₁ hw₁.1.1 hw₁.1.2 with ⟨_, hlt⟩ | ⟨hnext, _⟩
            · exact hlt
            · omega
          have hlt2 : x < off w₂ := by
            rcases hright_cases v w₂ hw₂.1.1 hw₂.1.2 with ⟨_, hlt⟩ | ⟨hnext, _⟩
            · exact hlt
            · omega
          dsimp only at heq
          have hoeq : off w₁ = off w₂ := by omega
          have h1 := hblk_le w₁; have h2 := hblk_le w₂
          rw [hw₁.2] at h1; rw [hw₂.2] at h2
          exact Fin.ext (by simp only [off, hw₁.2, hw₂.2] at hoeq; omega)
      simpa using hinj
    have hR2 : (R2.card : ℝ) ≤ (y : ℝ) * (cNext t i : ℝ) / (cWeight t i : ℝ) + 1 := by
      by_cases hilast : i + 1 < 2 * t
      · let bound := y * cWeight t (i + 1) / cWeight t i + 1
        have hR2_nat : R2.card ≤ bound := by
          have hinj : R2.card ≤ (Finset.range bound).card := by
            refine Finset.card_le_card_of_injOn (fun w => off w) ?_ ?_
            · intro w hw
              simp only [R2, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨⟨hvw, hlv⟩, hne⟩ := hw
              rcases hright_cases v w hvw hlv with ⟨h1, _⟩ | ⟨h2, hineq⟩
              · exact absurd h1 hne
              · have hw_blk : (blk w).1 = i + 1 := by omega
                rw [hw_blk] at hineq
                have hle_div : off w ≤ y * cWeight t (i + 1) / cWeight t i := by
                  rw [Nat.le_div_iff_mul_le (by omega : 0 < cWeight t i)]
                  have hsub : x * cWeight t (i + 1) + y * cWeight t (i + 1) =
                      cWeight t i * cWeight t (i + 1) * m := by
                    have hx_le : x ≤ cWeight t i * m := le_of_lt (hoff_lt v)
                    rw [← add_mul, Nat.add_sub_of_le hx_le]; ring
                  have hineq' : x * cWeight t (i + 1) + off w * cWeight t i < cWeight t i * cWeight t (i + 1) * m := hineq
                  omega
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro w₁ hw₁ w₂ hw₂ heq
              simp only [R2, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
              have hb1 : (blk w₁).1 = i + 1 := by
                rcases hright_cases v w₁ hw₁.1.1 hw₁.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hw₁.2
                · omega
              have hb2 : (blk w₂).1 = i + 1 := by
                rcases hright_cases v w₂ hw₂.1.1 hw₂.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hw₂.2
                · omega
              have h1 := hblk_le w₁; have h2 := hblk_le w₂
              rw [hb1] at h1; rw [hb2] at h2
              exact Fin.ext (by simp only [off, hb1, hb2] at heq; omega)
          simpa using hinj
        have hdivR : ((y * cWeight t (i + 1) / cWeight t i : ℕ) : ℝ) ≤
            (y : ℝ) * (cWeight t (i + 1) : ℝ) / (cWeight t i : ℝ) := by
          rw [le_div_iff₀ hciR]
          exact_mod_cast Nat.div_mul_le_self (y * cWeight t (i + 1)) (cWeight t i)
        have hR2R : (R2.card : ℝ) ≤ ((y * cWeight t (i + 1) / cWeight t i : ℕ) : ℝ) + 1 := by
          exact_mod_cast hR2_nat
        simp only [cNext]; linarith
      · have hR2_empty : R2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [R2, rightBad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hvw, hlv⟩, hne⟩ := hw
          rcases hright_cases v w hvw hlv with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hne h1
          · have := (blk w).2; omega
        rw [hR2_empty, Finset.card_empty]; simp; positivity
    have hR1R : (R1.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hR1
    have hsplitR : ((rightBad v).card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) := by
      exact_mod_cast hcard_split
    have hrew : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) =
        (y : ℝ) + (y : ℝ) * (cNext t i : ℝ) / (cWeight t i : ℝ) := by
      push_cast; field_simp
    linarith
  -- Sum over `v : Fin n` grouped by block `i : Fin (2 * t)` and offset `x < cWeight t i * m`
  have h6bad_real : (6 * (badTriples l).card : ℝ) ≤
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
      24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
    have hper_v : ∀ v : Fin n,
        ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) ≤
          ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
            ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
            ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
            ((cWeight t (blk v).1 : ℝ) ^ 2) +
          5 * (t : ℝ) * (m : ℝ) := by
      intro v
      set i := (blk v).1
      set x := off v
      set y := cWeight t i * m - x
      have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
      have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
      have hL := hleft_bound v
      have hR := hright_bound v
      have hR0 : (0 : ℝ) ≤ (rightBad v).card := Nat.cast_nonneg _
      have hprod : ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) ≤
          ((x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) + 1) *
          ((y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) + 1) :=
        mul_le_mul hL hR hR0 (by positivity)
      have hx_le : (x : ℝ) ≤ (cWeight t i : ℝ) * (m : ℝ) := by exact_mod_cast le_of_lt (hoff_lt v)
      have hy_le : (y : ℝ) ≤ (cWeight t i : ℝ) * (m : ℝ) := by
        exact_mod_cast Nat.sub_le (cWeight t i * m) x
      have hcp_le : ((cPrev t i + cWeight t i : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
        have h1 : cPrev t i ≤ t := by unfold cPrev; split_ifs; exact Nat.zero_le _; exact cWeight_le
        have h2 : cWeight t i ≤ t := cWeight_le
        exact_mod_cast (show cPrev t i + cWeight t i ≤ 2 * t by omega)
      have hcn_le : ((cWeight t i + cNext t i : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
        have h1 : cWeight t i ≤ t := cWeight_le
        have h2 : cNext t i ≤ t := cWeight_le
        exact_mod_cast (show cWeight t i + cNext t i ≤ 2 * t by omega)
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hlin1 : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) ≤ 2 * (t : ℝ) * (m : ℝ) := by
        rw [div_le_iff₀ hciR]
        have : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) ≤
            ((cWeight t i : ℝ) * (m : ℝ)) * (2 * (t : ℝ)) :=
          mul_le_mul hx_le hcp_le (by positivity) (by positivity)
        linarith
      have hlin2 : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) ≤ 2 * (t : ℝ) * (m : ℝ) := by
        rw [div_le_iff₀ hciR]
        have : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) ≤
            ((cWeight t i : ℝ) * (m : ℝ)) * (2 * (t : ℝ)) :=
          mul_le_mul hy_le hcn_le (by positivity) (by positivity)
        linarith
      have hmain_eq :
          ((x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ)) *
          ((y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ)) =
          ((x * y : ℕ) : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) *
            ((cWeight t i + cNext t i : ℕ) : ℝ) / ((cWeight t i : ℝ) ^ 2) := by
        push_cast; field_simp
      have h1le : (1 : ℝ) ≤ (t : ℝ) * (m : ℝ) := by nlinarith
      nlinarith [hprod, hmain_eq, hlin1, hlin2, h1le]
    have hsum_bad : ((badTriples l).card : ℝ) ≤
        ∑ v : Fin n, (((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) + 5 * (t : ℝ) * (m : ℝ)) := by
      calc ((badTriples l).card : ℝ)
          ≤ ∑ v : Fin n, ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) := by
              exact_mod_cast hbad_le_sum
        _ ≤ _ := Finset.sum_le_sum fun v _ => hper_v v
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bad
    -- Group the main sum by block `i : Fin (2 * t)`
    have hgroup : ∑ v : Fin n, ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) =
        ∑ i ∈ Finset.range (2 * t),
          (∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) := by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.range (2 * t)).biUnion (fun i => Finset.univ.filter (fun v : Fin n => (blk v).1 = i)) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
        exact ⟨(blk v).1, (blk v).2, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 * t)) : Set ℕ)
          (fun i => Finset.univ.filter (fun v : Fin n => (blk v).1 = i)) := by
        intro i _ j _ hij
        exact Finset.disjoint_filter.mpr fun v _ hi hj => hij (hi.symm.trans hj)
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin n => (blk v).1 = i),
          ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) =
          (∑ v ∈ Finset.univ.filter (fun v : Fin n => (blk v).1 = i),
            ((off v * (cWeight t i * m - off v) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hbi : (blk v).1 = i := (Finset.mem_filter.mp hv).2
        rw [hbi]
      rw [hconst]
      congr 3
      refine Finset.sum_bij (fun v _ => off v) ?_ ?_ ?_ ?_
      · intro v hv
        have hbi : (blk v).1 = i := (Finset.mem_filter.mp hv).2
        rw [Finset.mem_range, ← hbi]; exact hoff_lt v
      · intro v₁ hv₁ v₂ hv₂ heq
        have hb1 : (blk v₁).1 = i := (Finset.mem_filter.mp hv₁).2
        have hb2 : (blk v₂).1 = i := (Finset.mem_filter.mp hv₂).2
        have h1 := hblk_le v₁; have h2 := hblk_le v₂
        rw [hb1] at h1; rw [hb2] at h2
        exact Fin.ext (by simp only [off, hb1, hb2] at heq; omega)
      · intro x hx
        rw [Finset.mem_range] at hx
        have hlt_n : bStart i + x < n := by
          have h1 : bStart (i + 1) ≤ bStart (2 * t) := hbStart_mono (by omega)
          rw [hbStart_succ] at h1; rw [hbStart_end] at h1; omega
        let v : Fin n := ⟨bStart i + x, hlt_n⟩
        have hbv : (blk v).1 = i := hblk_unique v i (by simp [v]) (by rw [hbStart_succ]; simp [v]; omega)
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩, by simp [off, v, hbv]⟩
      · intro v _ ; rfl
    rw [hgroup] at hsum_bad
    have h6main : 6 * ∑ i ∈ Finset.range (2 * t),
          (∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) ≤
        (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (2 * t),
          6 * ((∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
            ((cWeight t i : ℝ) ^ 2)) ≤
          (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hci_pos : 1 ≤ cWeight t i := cWeight_pos hi
        have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
        have hsum_le : 6 * ∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ) ≤
            ((cWeight t i * m : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast six_mul_sum_x_sub (cWeight t i * m)
        have hrew : 6 * ((∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
            ((cWeight t i : ℝ) ^ 2)) =
            (6 * ∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            (((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
              ((cWeight t i : ℝ) ^ 2)) := by ring
        rw [hrew]
        have hcoef_nn : (0 : ℝ) ≤ ((cPrev t i + cWeight t i : ℕ) : ℝ) *
            ((cWeight t i + cNext t i : ℕ) : ℝ) / ((cWeight t i : ℝ) ^ 2) := by positivity
        calc _ ≤ ((cWeight t i * m : ℕ) : ℝ) ^ 3 *
              (((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
                ((cWeight t i : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hsum_le hcoef_nn
          _ = (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
              push_cast; field_simp
      calc _ ≤ ∑ i ∈ Finset.range (2 * t),
            (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 :=
          Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (2 * t),
            (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ)) * (m : ℝ) ^ 3 := by
          rw [Finset.sum_mul]
        _ = (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
          have h := sum_cTriple t
          have hR : (∑ i ∈ Finset.range (2 * t),
              (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ)) =
              (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 := by exact_mod_cast h
          rw [hR]
    have h6err : 6 * ((n : ℝ) * (5 * (t : ℝ) * (m : ℝ))) ≤
        24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
      have hnR : (n : ℝ) = (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by push_cast [n]; ring
      rw [hnR]
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hfactor : 30 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ≤ 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 := by
        have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 2 * ((t : ℝ) + 1) := by positivity
        have h2 : (30 : ℝ) ≤ 24 * (t : ℝ) * ((t : ℝ) + 1) := by nlinarith
        nlinarith only [hpos, h2]
      have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  -- Finish the asymptotic inequality
  have h6good_nat : 6 * (goodTriples l).ncard + 6 * (badTriples l).card = n * (n - 1) * (n - 2) := by
    rw [← mul_add, good_add_bad, six_mul_card_allTriples]
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ t * (t + 1) := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have h6goodR : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) -
      ((t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
       24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) ≤
      6 * ((goodTriples l).ncard : ℝ) := by
    have h1 : (6 * (goodTriples l).ncard : ℝ) + (6 * (badTriples l).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2]
        push_cast; ring
      rw [← hcast, ← h6good_nat]; push_cast; ring
    linarith
  have hnR : (n : ℝ) = (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by push_cast [n]; ring
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  rw [lt_div_iff₀ hn3pos]
  have hmlt : 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 < ε * (m : ℝ) := by
    have hdiv : (24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) / ε < (m : ℝ) := by
      linarith
    have := (div_lt_iff₀ hε).mp hdiv
    linarith
  have hstep := even_asymp_step t m ht hm3 ε hε hmlt
  rw [← hnR] at hstep
  linarith

private theorem solve_H2 : OMA.R_arxiv_2212_13719_R1.H2 := by
  intro k hk ε hε
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 1 ≤ t := by omega
    rw [← two_mul]
    exact solve_even t ht ε hε
  · have ht : 1 ≤ t + 1 := by omega
    have heq : 2 * t + 1 = 2 * (t + 1) - 1 := by omega
    rw [heq]
    exact solve_odd (t + 1) ht ε hε

end Arxiv221213719H2

theorem OMA.solution : OMA.R_arxiv_2212_13719_R1.H2 :=
  Arxiv221213719H2.solve_H2

