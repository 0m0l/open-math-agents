import OMAStatements.S_mo_121104

-- Reduction mo-121104.R1 of How many curves in a family possess a rational point?
-- Credit: @malexbrunken
--
-- We unconditionally prove:
--   1. Every positive natural number m decomposes as d * k^2 with d squarefree and k >= 1.
--   2. Solubility of f(x) = n * y^2 over Q is invariant under multiplying n by nonzero squares.
--   3. Telescoping tail bound: for any K >= 1, the number of integers m in [1, h] divisible by
--      some square k^2 with k > K is at most h / K.
--   4. Consequently, the zero-density conjecture for all integral twists n in [-h, h] reduces to:
--        H1: zero density among positive squarefree twists d in [1, h], and
--        H2: zero density among negative squarefree twists -d with d in [1, h].

namespace OMA.R_mo_121104_R1

open Filter Topology
open scoped Classical
open OMA.S_mo_121104 (solubleTwists)

private lemma exists_squarefree_mul_sq :
    ∀ m : ℕ, 0 < m → ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ Squarefree d ∧ m = d * k ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hsf : Squarefree m
    · exact ⟨m, 1, hm, by decide, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨r, hr, hnu⟩ := hsf
      have hr_ne0 : r ≠ 0 := by
        intro h0
        subst h0
        simp only [mul_zero, zero_dvd_iff] at hr
        omega
      have hr_gt1 : 1 < r := by
        have hne1 : r ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
        omega
      obtain ⟨q, hq⟩ := hr
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        simp at hq
        omega
      have hq_lt : q < m := by
        have hr2 : 2 ≤ r * r := by nlinarith
        nlinarith
      obtain ⟨d, k, hd, hk, hdsf, hqeq⟩ := ih q hq_lt hq_pos
      refine ⟨d, r * k, hd, Nat.mul_pos (by omega) hk, hdsf, ?_⟩
      rw [hq, hqeq]
      ring

private lemma telescoping_inv_sq_le (K h : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
  by_cases hle : h < K + 1
  · have hemp : Finset.Icc (K + 1) h = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hstep : ∀ k ∈ Finset.Icc (K + 1) h,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hkm.ne' hkr.ne']
      rw [show (1 : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 by ring]
      rw [div_le_div_iff₀ (sq_pos_of_pos hkr) (mul_pos hkm hkr)]
      nlinarith
    calc
      (∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ ∑ k ∈ Finset.Icc (K + 1) h, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (K : ℝ) - 1 / (h : ℝ) := by
          have hKh : K + 1 ≤ h := by omega
          clear hle hstep
          induction h, hKh using Nat.le_induction with
          | base =>
            simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one,
              add_sub_cancel_right]
          | succ n hn ih =>
            rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ n + 1), ih]
            simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
            ring
      _ ≤ 1 / (K : ℝ) := by
          have hh : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
          linarith

private lemma card_multiples_sq_le (h k : ℕ) (hk : 1 ≤ k) :
    (((Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)).card : ℝ) ≤ (h : ℝ) / ((k : ℝ) ^ 2) := by
  have hk2 : 0 < k ^ 2 := pow_pos (by omega) 2
  have hsub : (Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m) ⊆
      (Finset.Icc 1 (h / k ^ 2)).image (fun q => q * k ^ 2) := by
    intro m hm
    obtain ⟨hmI, q, rfl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := Finset.mem_Icc.mp hmI
    refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by ring⟩
    · by_contra h0
      have : q = 0 := by omega
      subst this
      simp at hm1
    · exact (Nat.le_div_iff_mul_le hk2).mpr (by linarith)
  have hcard : ((Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)).card ≤ h / k ^ 2 := by
    calc ((Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)).card
        ≤ ((Finset.Icc 1 (h / k ^ 2)).image (fun q => q * k ^ 2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (h / k ^ 2)).card := Finset.card_image_le
      _ = h / k ^ 2 := by simp [Nat.card_Icc]
  have hmul : ((h / k ^ 2 : ℕ) : ℝ) * ((k : ℝ) ^ 2) ≤ (h : ℝ) := by
    have : (h / k ^ 2) * k ^ 2 ≤ h := Nat.div_mul_le_self h (k ^ 2)
    exact_mod_cast this
  calc (((Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)).card : ℝ)
      ≤ ((h / k ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ (h : ℝ) / ((k : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).mpr hmul

private lemma card_large_sq_tail_le (h K : ℕ) (hK : 1 ≤ K) :
    (((Finset.Icc 1 h).filter (fun m : ℕ => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m)).card : ℝ) ≤
      (h : ℝ) / (K : ℝ) := by
  have hsub : (Finset.Icc 1 h).filter (fun m : ℕ => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m) ⊆
      (Finset.Icc (K + 1) h).biUnion (fun k => (Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)) := by
    intro m hm
    obtain ⟨hmI, k, hkK, hkdvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := Finset.mem_Icc.mp hmI
    have hk_le : k ≤ h := by
      have hk2_le : k ^ 2 ≤ m := Nat.le_of_dvd (by omega) hkdvd
      have hk_le_k2 : k ≤ k ^ 2 := by nlinarith
      omega
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, Finset.mem_filter.mpr ⟨hmI, hkdvd⟩⟩
  calc
    (((Finset.Icc 1 h).filter (fun m : ℕ => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m)).card : ℝ)
      ≤ (((Finset.Icc (K + 1) h).biUnion
          (fun k => (Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ k ∈ Finset.Icc (K + 1) h,
          (((Finset.Icc 1 h).filter (fun m : ℕ => k ^ 2 ∣ m)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc (K + 1) h, (h : ℝ) / ((k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        exact card_multiples_sq_le h k hk1
    _ = (h : ℝ) * ∑ k ∈ Finset.Icc (K + 1) h, (1 : ℝ) / ((k : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (h : ℝ) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (telescoping_inv_sq_le K h hK) (Nat.cast_nonneg h)
    _ = (h : ℝ) / (K : ℝ) := by ring

private lemma soluble_pos_bound (f : Polynomial ℤ) (h K : ℕ) (hK : 1 ≤ K) :
    (((Finset.Icc 1 h).filter
        (fun m : ℕ => ∃ x y : ℚ, f.aeval x = (m : ℚ) * y ^ 2)).card : ℝ) ≤
      (K : ℝ) * (((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) +
      (h : ℝ) / (K : ℝ) := by
  let S := (Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = (m : ℚ) * y ^ 2)
  let Sf := (Finset.Icc 1 h).filter
    (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)
  let T := (Finset.Icc 1 h).filter (fun m : ℕ => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m)
  let U := (Finset.Icc 1 K).biUnion (fun k => Sf.image (fun d : ℕ => d * k ^ 2))
  have hsub : S ⊆ U ∪ T := by
    intro m hm
    obtain ⟨hmI, x, y, hxy⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨d, k, hd, hk, hdsf, rfl⟩ := exists_squarefree_mul_sq m (by omega)
    by_cases hkK : k ≤ K
    · refine Finset.mem_union_left T ?_
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkK⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, ?_⟩, hdsf, ?_⟩, rfl⟩
      · have : d ≤ d * k ^ 2 := Nat.le_mul_of_pos_right d (pow_pos hk 2)
        omega
      · refine ⟨x, (k : ℚ) * y, ?_⟩
        rw [hxy]
        push_cast
        ring
    · refine Finset.mem_union_right U ?_
      exact Finset.mem_filter.mpr ⟨hmI, k, by omega, ⟨d, by ring⟩⟩
  have hU : (U.card : ℝ) ≤ (K : ℝ) * (Sf.card : ℝ) := by
    have h1 : U.card ≤ ∑ k ∈ Finset.Icc 1 K, (Sf.image (fun d : ℕ => d * k ^ 2)).card :=
      Finset.card_biUnion_le
    have h2 : (∑ k ∈ Finset.Icc 1 K, (Sf.image (fun d : ℕ => d * k ^ 2)).card) ≤
        ∑ _k ∈ Finset.Icc 1 K, Sf.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have h3 : (∑ _k ∈ Finset.Icc 1 K, Sf.card) = K * Sf.card := by
      simp [Finset.sum_const, Nat.card_Icc]
    have : U.card ≤ K * Sf.card := (h1.trans h2).trans_eq h3
    exact_mod_cast this
  have hcard : (S.card : ℝ) ≤ (U.card : ℝ) + (T.card : ℝ) := by
    have : S.card ≤ U.card + T.card := (Finset.card_le_card hsub).trans (Finset.card_union_le U T)
    exact_mod_cast this
  linarith [card_large_sq_tail_le h K hK]

private lemma soluble_neg_bound (f : Polynomial ℤ) (h K : ℕ) (hK : 1 ≤ K) :
    (((Finset.Icc 1 h).filter
        (fun m : ℕ => ∃ x y : ℚ, f.aeval x = -(m : ℚ) * y ^ 2)).card : ℝ) ≤
      (K : ℝ) * (((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) +
      (h : ℝ) / (K : ℝ) := by
  let S := (Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = -(m : ℚ) * y ^ 2)
  let Sf := (Finset.Icc 1 h).filter
    (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)
  let T := (Finset.Icc 1 h).filter (fun m : ℕ => ∃ k : ℕ, K < k ∧ k ^ 2 ∣ m)
  let U := (Finset.Icc 1 K).biUnion (fun k => Sf.image (fun d : ℕ => d * k ^ 2))
  have hsub : S ⊆ U ∪ T := by
    intro m hm
    obtain ⟨hmI, x, y, hxy⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmh⟩ := Finset.mem_Icc.mp hmI
    obtain ⟨d, k, hd, hk, hdsf, rfl⟩ := exists_squarefree_mul_sq m (by omega)
    by_cases hkK : k ≤ K
    · refine Finset.mem_union_left T ?_
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkK⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd, ?_⟩, hdsf, ?_⟩, rfl⟩
      · have : d ≤ d * k ^ 2 := Nat.le_mul_of_pos_right d (pow_pos hk 2)
        omega
      · refine ⟨x, (k : ℚ) * y, ?_⟩
        rw [hxy]
        push_cast
        ring
    · refine Finset.mem_union_right U ?_
      exact Finset.mem_filter.mpr ⟨hmI, k, by omega, ⟨d, by ring⟩⟩
  have hU : (U.card : ℝ) ≤ (K : ℝ) * (Sf.card : ℝ) := by
    have h1 : U.card ≤ ∑ k ∈ Finset.Icc 1 K, (Sf.image (fun d : ℕ => d * k ^ 2)).card :=
      Finset.card_biUnion_le
    have h2 : (∑ k ∈ Finset.Icc 1 K, (Sf.image (fun d : ℕ => d * k ^ 2)).card) ≤
        ∑ _k ∈ Finset.Icc 1 K, Sf.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have h3 : (∑ _k ∈ Finset.Icc 1 K, Sf.card) = K * Sf.card := by
      simp [Finset.sum_const, Nat.card_Icc]
    have : U.card ≤ K * Sf.card := (h1.trans h2).trans_eq h3
    exact_mod_cast this
  have hcard : (S.card : ℝ) ≤ (U.card : ℝ) + (T.card : ℝ) := by
    have : S.card ≤ U.card + T.card := (Finset.card_le_card hsub).trans (Finset.card_union_le U T)
    exact_mod_cast this
  linarith [card_large_sq_tail_le h K hK]

private lemma solubleTwists_card_le (f : Polynomial ℤ) (h : ℕ) :
    (solubleTwists f h).card ≤
      1 +
      ((Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = (m : ℚ) * y ^ 2)).card +
      ((Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = -(m : ℚ) * y ^ 2)).card := by
  let P := (Finset.Icc (1 : ℕ) h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = (m : ℚ) * y ^ 2)
  let N := (Finset.Icc (1 : ℕ) h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = -(m : ℚ) * y ^ 2)
  have hsub : solubleTwists f h ⊆ ({(0 : ℤ)} ∪ P.image (fun m : ℕ => (m : ℤ))) ∪
      N.image (fun m : ℕ => -(m : ℤ)) := by
    intro n hn
    unfold solubleTwists at hn
    obtain ⟨hnI, x, y, hxy⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hnI
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_image.mpr ⟨(-n).toNat, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, x, y, ?_⟩
      have hcast : -(((-n).toNat : ℕ) : ℚ) = (n : ℚ) := by
        have : (((-n).toNat : ℤ)) = -n := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (show -(((-n).toNat : ℤ)) = n by omega)
      rw [hcast]
      exact hxy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨n.toNat, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, x, y, ?_⟩
      have hcast : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n))
      rw [hcast]
      exact hxy
  calc (solubleTwists f h).card
      ≤ (({(0 : ℤ)} ∪ P.image (fun m : ℕ => (m : ℤ))) ∪
          N.image (fun m : ℕ => -(m : ℤ))).card := Finset.card_le_card hsub
    _ ≤ ({(0 : ℤ)} ∪ P.image (fun m : ℕ => (m : ℤ))).card +
          (N.image (fun m : ℕ => -(m : ℤ))).card := Finset.card_union_le _ _
    _ ≤ ({(0 : ℤ)} : Finset ℤ).card + (P.image (fun m : ℕ => (m : ℤ))).card +
          (N.image (fun m : ℕ => -(m : ℤ))).card := by
        have := Finset.card_union_le {(0 : ℤ)} (P.image (fun m : ℕ => (m : ℤ)))
        omega
    _ ≤ 1 + P.card + N.card := by
        have h1 : (P.image (fun m : ℕ => (m : ℤ))).card ≤ P.card := Finset.card_image_le
        have h2 : (N.image (fun m : ℕ => -(m : ℤ))).card ≤ N.card := Finset.card_image_le
        simp only [Finset.card_singleton]
        omega

/-- Positive squarefree soluble twists have density zero. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree →
    Tendsto (fun h : ℕ =>
        (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ))
      atTop (𝓝 0)

/-- Negative squarefree soluble twists have density zero. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree →
    Tendsto (fun h : ℕ =>
        (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ))
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_121104.main := by
  intro h1 h2 f hf hdeg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_gt (4 / ε)
  let K := max K0 1
  have hK1 : 1 ≤ K := le_max_right K0 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_gt : 4 / ε < (K : ℝ) := lt_of_lt_of_le hK0 (Nat.cast_le.mpr (le_max_left K0 1))
  have htail : 1 / (K : ℝ) < ε / 4 := by
    rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  have hp := Metric.tendsto_atTop.mp (h1 f hf hdeg) (ε / (4 * (K : ℝ))) (by positivity)
  have hn := Metric.tendsto_atTop.mp (h2 f hf hdeg) (ε / (4 * (K : ℝ))) (by positivity)
  obtain ⟨N1, hN1⟩ := hp
  obtain ⟨N2, hN2⟩ := hn
  obtain ⟨N3, hN3⟩ := exists_nat_gt (4 / ε)
  refine ⟨max (max N1 N2) (max N3 1), fun h hh => ?_⟩
  have hh1 : N1 ≤ h := le_trans (le_trans (le_max_left N1 N2) (le_max_left _ _)) hh
  have hh2 : N2 ≤ h := le_trans (le_trans (le_max_right N1 N2) (le_max_left _ _)) hh
  have hh3 : N3 ≤ h := le_trans (le_trans (le_max_left N3 1) (le_max_right _ _)) hh
  have hh_pos : 1 ≤ h := le_trans (le_trans (le_max_right N3 1) (le_max_right _ _)) hh
  have hhr : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : (0 : ℝ) < 2 * (h : ℝ) + 1 := by linarith
  have hden_ge : 2 * (h : ℝ) ≤ 2 * (h : ℝ) + 1 := by linarith
  have hdist1 := hN1 h hh1
  have hdist2 := hN2 h hh2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist1 hdist2
  have hbd_tot : ((solubleTwists f h).card : ℝ) ≤
      1 +
      (K : ℝ) * (((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) +
      (K : ℝ) * (((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) +
      2 * ((h : ℝ) / (K : ℝ)) := by
    have h0 : ((solubleTwists f h).card : ℝ) ≤
        1 +
        (((Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = (m : ℚ) * y ^ 2)).card : ℝ) +
        (((Finset.Icc 1 h).filter (fun m : ℕ => ∃ x y : ℚ, f.aeval x = -(m : ℚ) * y ^ 2)).card : ℝ) := by
      exact_mod_cast solubleTwists_card_le f h
    have hp_b := soluble_pos_bound f h K hK1
    have hn_b := soluble_neg_bound f h K hK1
    linarith
  have h1_term : 1 / (2 * (h : ℝ) + 1) < ε / 4 := by
    have hN3_lt : 4 / ε < (h : ℝ) := lt_of_lt_of_le hN3 (Nat.cast_le.mpr hh3)
    have h4 : 4 < (h : ℝ) * ε := (div_lt_iff₀ hε).mp hN3_lt
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hp_term : (K : ℝ) * (((Finset.Icc 1 h).filter
      (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) /
      (2 * (h : ℝ) + 1) < ε / 4 := by
    have hmul : (K : ℝ) * ((((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ)) <
        (K : ℝ) * (ε / (4 * (K : ℝ))) := mul_lt_mul_of_pos_left hdist1 hK_pos
    have hsimp : (K : ℝ) * (ε / (4 * (K : ℝ))) = ε / 4 := by field_simp [hK_pos.ne']
    rw [hsimp] at hmul
    calc (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) /
            (2 * (h : ℝ) + 1)
        ≤ (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) /
            (h : ℝ) := div_le_div_of_nonneg_left (by positivity) hhr (by linarith)
      _ = (K : ℝ) * ((((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ)) := by
            ring
      _ < ε / 4 := hmul
  have hn_term : (K : ℝ) * (((Finset.Icc 1 h).filter
      (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) /
      (2 * (h : ℝ) + 1) < ε / 4 := by
    have hmul : (K : ℝ) * ((((Finset.Icc 1 h).filter
        (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ)) <
        (K : ℝ) * (ε / (4 * (K : ℝ))) := mul_lt_mul_of_pos_left hdist2 hK_pos
    have hsimp : (K : ℝ) * (ε / (4 * (K : ℝ))) = ε / 4 := by field_simp [hK_pos.ne']
    rw [hsimp] at hmul
    calc (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) /
            (2 * (h : ℝ) + 1)
        ≤ (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) /
            (h : ℝ) := div_le_div_of_nonneg_left (by positivity) hhr (by linarith)
      _ = (K : ℝ) * ((((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) / (h : ℝ)) := by
            ring
      _ < ε / 4 := hmul
  have htail_term : (2 * ((h : ℝ) / (K : ℝ))) / (2 * (h : ℝ) + 1) < ε / 4 := by
    calc (2 * ((h : ℝ) / (K : ℝ))) / (2 * (h : ℝ) + 1)
        ≤ (2 * ((h : ℝ) / (K : ℝ))) / (2 * (h : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
      _ = 1 / (K : ℝ) := by field_simp [hhr.ne', hK_pos.ne']
      _ < ε / 4 := htail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ((solubleTwists f h).card : ℝ) / (2 * (h : ℝ) + 1)
      ≤ (1 +
          (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) +
          (K : ℝ) * (((Finset.Icc 1 h).filter
            (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) +
          2 * ((h : ℝ) / (K : ℝ))) / (2 * (h : ℝ) + 1) :=
        div_le_div_of_nonneg_right hbd_tot hden.le
    _ = 1 / (2 * (h : ℝ) + 1) +
        (K : ℝ) * (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = (d : ℚ) * y ^ 2)).card : ℝ) /
          (2 * (h : ℝ) + 1) +
        (K : ℝ) * (((Finset.Icc 1 h).filter
          (fun d : ℕ => Squarefree d ∧ ∃ x y : ℚ, f.aeval x = -(d : ℚ) * y ^ 2)).card : ℝ) /
          (2 * (h : ℝ) + 1) +
        (2 * ((h : ℝ) / (K : ℝ))) / (2 * (h : ℝ) + 1) := by ring
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

end OMA.R_mo_121104_R1
