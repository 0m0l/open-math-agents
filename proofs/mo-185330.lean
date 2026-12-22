import OMAStatements.S_mo_185330
import Mathlib

/-!
We write `sigma n k x` as the elementary symmetric function of the multiset of coordinates and
derive the recursion `σ_{k+1}(a, t) = a σ_k(t) + σ_{k+1}(t)`, which gives explicit formulas for
`n ≤ 4`. Then we split on which coordinates vanish. The only nontrivial branches are those where
`k + 1` is less than the number of nonzero coordinates: for `k = 1`, `Σ x_i^2 = σ_1^2 - 2σ_2 = 0`;
for `n = 4, k = 2`, the sum of squares of the triple products equals `σ_3^2 - 2σ_2σ_4 = 0`.
-/

open OMA.S_mo_185330 in
theorem OMA.solution : type_of% @OMA.S_mo_185330.main := by
  have hs : ∀ (n k : ℕ) (x : Fin n → ℝ),
      sigma n k x = Multiset.esymm ((List.ofFn x : List ℝ) : Multiset ℝ) k := by
    intro n k x
    rw [sigma, ← Finset.esymm_map_val, Fin.univ_val_map]
  have hcons : ∀ (a : ℝ) (s : Multiset ℝ) (k : ℕ),
      Multiset.esymm (a ::ₘ s) (k + 1) = a * Multiset.esymm s k + Multiset.esymm s (k + 1) := by
    intro a s k
    simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
    ring
  have hrec : ∀ (n k : ℕ) (x : Fin (n + 1) → ℝ), sigma (n + 1) (k + 1) x =
      x 0 * sigma n k (fun i => x i.succ) + sigma n (k + 1) (fun i => x i.succ) := by
    intro n k x
    rw [hs, hs, hs, List.ofFn_succ, ← Multiset.cons_coe, hcons]
  have h0 : ∀ (n : ℕ) (x : Fin n → ℝ), sigma n 0 x = 1 := by
    intro n x
    rw [sigma, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
  have hz : ∀ (k : ℕ) (x : Fin 0 → ℝ), sigma 0 (k + 1) x = 0 := by
    intro k x
    rw [hs, List.ofFn_zero, Multiset.coe_nil, Multiset.esymm, Multiset.powersetCard_zero_right,
      Multiset.map_zero, Multiset.sum_zero]
  have S2 : ∀ a b : ℝ, sigma 2 1 ![a, b] = a + b ∧ sigma 2 2 ![a, b] = a * b := by
    intro a b
    refine ⟨?_, ?_⟩ <;> simp only [hrec, h0, hz, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring
  have S3 : ∀ a b c : ℝ, sigma 3 1 ![a, b, c] = a + b + c ∧
      sigma 3 2 ![a, b, c] = a * b + a * c + b * c ∧ sigma 3 3 ![a, b, c] = a * b * c := by
    intro a b c
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hrec, h0, hz, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      ring
  have S4 : ∀ a b c d : ℝ, sigma 4 1 ![a, b, c, d] = a + b + c + d ∧
      sigma 4 2 ![a, b, c, d] = a * b + a * c + a * d + b * c + b * d + c * d ∧
      sigma 4 3 ![a, b, c, d] = a * b * c + a * b * d + a * c * d + b * c * d ∧
      sigma 4 4 ![a, b, c, d] = a * b * c * d := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [hrec, h0, hz, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring
  have Z2 : ∀ a b : ℝ, zeros 2 ![a, b] = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) :=
    fun _ _ => (Finset.card_filter _ _).trans (Fin.sum_univ_two _)
  have Z3 : ∀ a b c : ℝ, zeros 3 ![a, b, c] =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) :=
    fun _ _ _ => (Finset.card_filter _ _).trans (Fin.sum_univ_three _)
  have Z4 : ∀ a b c d : ℝ, zeros 4 ![a, b, c, d] =
      (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) +
        (if d = 0 then 1 else 0) :=
    fun _ _ _ _ => (Finset.card_filter _ _).trans (Fin.sum_univ_four _)
  intro n hn k hk1 hk2 x
  obtain rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  · obtain rfl : k = 1 := by omega
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
    rw [show (1 : ℕ) + 1 = 2 from rfl, (S2 a b).1, (S2 a b).2, Z2]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, x = ![a, b, c] :=
      ⟨x 0, x 1, x 2, by ext i; fin_cases i <;> rfl⟩
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · rw [show (1 : ℕ) + 1 = 2 from rfl, (S3 a b c).1, (S3 a b c).2.1, Z3]
      constructor
      · rintro ⟨h1, h2⟩
        have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by linear_combination (a + b + c) * h1 - 2 * h2
        have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg b, sq_nonneg c]) (sq_nonneg a))
        have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg a, sq_nonneg c]) (sq_nonneg b))
        have hc : c = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg a, sq_nonneg b]) (sq_nonneg c))
        simp [ha, hb, hc]
      · intro hzc
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
          simp [ha, hb, hc] at hzc ⊢
    · rw [show (2 : ℕ) + 1 = 3 from rfl, (S3 a b c).2.1, (S3 a b c).2.2, Z3]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℝ, x = ![a, b, c, d] :=
      ⟨x 0, x 1, x 2, x 3, by ext i; fin_cases i <;> rfl⟩
    obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · rw [show (1 : ℕ) + 1 = 2 from rfl, (S4 a b c d).1, (S4 a b c d).2.1, Z4]
      constructor
      · rintro ⟨h1, h2⟩
        have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
          linear_combination (a + b + c + d) * h1 - 2 * h2
        have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]) (sq_nonneg a))
        have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]) (sq_nonneg b))
        have hc : c = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]) (sq_nonneg c))
        have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).1
          (le_antisymm (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]) (sq_nonneg d))
        simp [ha, hb, hc, hd]
      · intro hzc
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
          by_cases hd : d = 0 <;> simp [ha, hb, hc, hd] at hzc ⊢
    · rw [show (2 : ℕ) + 1 = 3 from rfl, (S4 a b c d).2.1, (S4 a b c d).2.2.1, Z4]
      constructor
      · rintro ⟨h1, h2⟩
        have hsum : (a * b * c) ^ 2 + (a * b * d) ^ 2 + (a * c * d) ^ 2 + (b * c * d) ^ 2 = 0 := by
          linear_combination (a * b * c + a * b * d + a * c * d + b * c * d) * h2 -
            2 * (a * b * c * d) * h1
        have hT : (a * b * c) ^ 2 = 0 := le_antisymm
          (by linarith [sq_nonneg (a * b * d), sq_nonneg (a * c * d), sq_nonneg (b * c * d)])
          (sq_nonneg _)
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
          by_cases hd : d = 0 <;> simp [ha, hb, hc, hd] at h1 h2 hT ⊢
      · intro hzc
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
          by_cases hd : d = 0 <;> simp [ha, hb, hc, hd] at hzc ⊢
    · rw [show (3 : ℕ) + 1 = 4 from rfl, (S4 a b c d).2.2.1, (S4 a b c d).2.2.2, Z4]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        by_cases hd : d = 0 <;> simp [ha, hb, hc, hd]
