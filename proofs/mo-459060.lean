import OMAStatements.S_mo_459060
import Mathlib

open Matrix in
open OMA.S_mo_459060 in
theorem OMA.solution : type_of% @OMA.S_mo_459060.main := by
  have hsumgen : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ i = 0 := by
    intro m
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ m ih =>
      have : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by ring
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
      ring
  constructor
  · -- Question 1: path on three vertices
    refine ⟨3, !![0, 1, 0; 1, 0, 1; 0, 1, 0], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp
      · intro i j; fin_cases i <;> fin_cases j <;> simp
      · intro i; fin_cases i <;> simp
    · set w : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0] with hw
      have hR : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (laplacian w *ᵥ x) = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
        intro x
        simp [laplacian, hw, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.diagonal]
        ring
      have hN : ∀ x : Fin 3 → ℝ, x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        intro x
        simp [dotProduct, Fin.sum_univ_three]
        ring
      have hb : BddAbove ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x)) ''
          {x | x ≠ 0}) := by
        refine ⟨3, ?_⟩
        rintro _ ⟨x, -, rfl⟩
        show (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x) ≤ 3
        rw [hR, hN]
        refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
        nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0 - x 2)]
      have h3 : (3 : ℝ) ∈ ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x)) ''
          {x | x ≠ 0}) := by
        refine ⟨![1, -2, 1], ?_, ?_⟩
        · intro h
          have := congrFun h 0
          simp at this
        · show (![1, -2, 1] ⬝ᵥ (laplacian w *ᵥ ![1, -2, 1])) / (![1, -2, 1] ⬝ᵥ ![1, -2, 1]) = (3 : ℝ)
          rw [hR, hN]
          have a0 : (![1, -2, 1] : Fin 3 → ℝ) 0 = 1 := rfl
          have a1 : (![1, -2, 1] : Fin 3 → ℝ) 1 = -2 := rfl
          have a2 : (![1, -2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
          rw [a0, a1, a2]
          norm_num
      have he : 9 ≤ eigenvalueBound w := by
        have := le_csSup hb h3
        unfold eigenvalueBound
        push_cast
        linarith
      have hsum : (∑ i, ∑ j, w i j) = 4 := by
        simp [hw, Fin.sum_univ_three]
        norm_num
      have hinf : (-4 : ℝ) ≤ sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, w i j * X i j) ''
          {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
        refine le_csInf ⟨_, 1, ⟨fun i => Matrix.one_apply_eq i, Matrix.PosSemidef.one⟩, rfl⟩ ?_
        rintro _ ⟨X, ⟨hd, hX⟩, rfl⟩
        have h1 := hX.dotProduct_mulVec_nonneg ![1, 1, 0]
        have h2 := hX.dotProduct_mulVec_nonneg ![0, 1, 1]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hd] at h1 h2
        show (-4 : ℝ) ≤ ∑ i, ∑ j, w i j * X i j
        simp [hw, Fin.sum_univ_three]
        linarith
      have hs : sdpBound w ≤ 8 := by
        unfold sdpBound
        rw [hsum]
        linarith
      intro h
      linarith
  · -- Question 2 fails: complete graphs
    rintro ⟨α, hα, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / α)
    have hkα : 4 < α * (2 * (k : ℝ) + 2) := by
      have : 2 < α * k := by
        have := (div_lt_iff₀ hα).1 hk
        linarith
      linarith
    set n : ℕ := 2 * k + 2 with hn
    set w : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1 with hw
    have hG : IsWeightedGraph w := by
      refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
      · simp only [hw]; by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij]
      · simp only [hw]; split_ifs <;> norm_num
      · simp [hw]
    have e : ∀ i j : Fin n, (if i = j then (0 : ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
      intro i j; split_ifs <;> simp
    have hL : ∀ (u : Fin n → ℝ) (i : Fin n),
        (laplacian w *ᵥ u) i = (n : ℝ) * u i - ∑ j, u j := by
      intro u i
      have hdeg : ∑ j, w i j = (n : ℝ) - 1 := by
        simp [hw, e, Finset.sum_sub_distrib]
      have hwu : ∑ j, w i j * u j = ∑ j, u j - u i := by
        simp [hw, e, sub_mul, Finset.sum_sub_distrib]
      simp only [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
      rw [hdeg]
      have : (w *ᵥ u) i = ∑ j, w i j * u j := rfl
      rw [this, hwu]
      ring
    have hcut : ∀ x : Fin n → ℝ, (∀ i, x i * x i = 1) →
        cutValue w x = (n : ℝ) ^ 2 - (∑ i, x i) ^ 2 := by
      intro x hx
      unfold cutValue
      have h1 : ∀ i, ∑ j, w i j * (1 - x i * x j) = ∑ j, (1 - x i * x j) := by
        intro i
        simp only [hw, e, sub_mul, one_mul, Finset.sum_sub_distrib]
        simp [hx i]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, ← Finset.sum_mul]
      simp
      ring
    have hn2 : (n : ℝ) = 2 * (k : ℝ) + 2 := by simp [hn]
    have hpos : 0 < n := by omega
    set z : Fin n := ⟨0, hpos⟩ with hz
    set v : Fin n → ℝ := fun i => if i = z then (n : ℝ) - 1 else -1 with hv
    have ev : ∀ i : Fin n, v i = -1 + (if i = z then (n : ℝ) else 0) := by
      intro i; simp only [hv]; split_ifs <;> ring
    have hvsum : ∑ i, v i = 0 := by
      simp [ev, Finset.sum_add_distrib]
    have hvne : ∀ i, v i ≠ 0 := by
      intro i
      simp only [hv]
      split_ifs
      · rw [hn2]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      · norm_num
    have hdom : IsDominantEigenvector w v := by
      refine ⟨fun h0 => hvne z (congrFun h0 z), (n : ℝ), ?_, ?_⟩
      · funext i
        rw [hL, hvsum]
        simp
      · intro ν u hu hLu
        by_contra hlt
        push Not at hlt
        apply hu
        have hi : ∀ i, ((n : ℝ) - ν) * u i = ∑ j, u j := by
          intro i
          have := congrFun hLu i
          rw [hL] at this
          simp only [Pi.smul_apply, smul_eq_mul] at this
          linarith
        have hnν : (n : ℝ) - ν ≠ 0 := by linarith
        have hc : ∀ i, u i = (∑ j, u j) / ((n : ℝ) - ν) := by
          intro i
          rw [eq_div_iff hnν, mul_comm]
          exact hi i
        have hS : ∑ j, u j = (n : ℝ) * ((∑ j, u j) / ((n : ℝ) - ν)) := by
          conv_lhs => rw [Finset.sum_congr rfl (fun i _ => hc i)]
          simp
        have hS0 : ∑ j, u j = 0 := by
          have h1 : (∑ j, u j) * ((n : ℝ) - ν) = (n : ℝ) * (∑ j, u j) := by
            field_simp at hS
            linarith
          have h2 : ν * (∑ j, u j) = 0 := by linarith
          have hν : ν ≠ 0 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          exact (mul_eq_zero.1 h2).resolve_left hν
        funext i
        rw [hc i, hS0]
        simp
    set y : Fin n → ℝ := fun i => (-1 : ℝ) ^ (i : ℕ) with hy
    have hysign : IsSignVector y := fun i => neg_one_pow_eq_or ℝ _
    have hyy : ∀ i, y i * y i = 1 := by
      intro i
      rcases hysign i with h | h <;> rw [h] <;> norm_num
    have hysum : ∑ i, y i = 0 := by
      have h1 : ∑ i : Fin n, y i = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i :=
        Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) n
      rw [h1, hn]
      exact hsumgen k
    have hr : ∀ i, signRound v i = -1 + (if i = z then (2 : ℝ) else 0) := by
      intro i
      simp only [signRound, hv]
      by_cases hiz : i = z
      · have : (0 : ℝ) < (n : ℝ) - 1 := by
          rw [hn2]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
        simp [hiz, this]
        norm_num
      · simp [hiz]
    have hrr : ∀ i, signRound v i * signRound v i = 1 := by
      intro i
      rw [hr]
      split_ifs <;> norm_num
    have hrsum : ∑ i, signRound v i = 2 - (n : ℝ) := by
      simp [hr, Finset.sum_add_distrib]
      ring
    have key := h n w hG v hdom hvne y hysign
    rw [hcut y hyy, hcut _ hrr, hysum, hrsum, hn2] at key
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
