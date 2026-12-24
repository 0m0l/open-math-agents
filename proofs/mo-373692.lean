import OMAStatements.S_mo_373692
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_373692.Pf

open OMA.S_mo_373692 Finset

theorem prodFin_eq (n : ℕ) (F : ℕ → ℚ) : prodFin n F = ∏ i ∈ range n, F i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodFin, ih, prod_range_succ]

theorem sumFin_eq (n : ℕ) (F : ℕ → ℚ) : sumFin n F = ∑ i ∈ range n, F i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin, ih, sum_range_succ]

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem prod_left (c : ℚ) (k : ℕ) :
    ∏ j ∈ range k, (c * ((k : ℚ) - j)) = c ^ k * (k.factorial : ℚ) := by
  rw [← prod_range_reflect]
  have : ∀ j ∈ range k, c * ((k : ℚ) - ((k - 1 - j : ℕ) : ℚ)) = c * ((j : ℚ) + 1) := by
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast; rfl

theorem prod_right (c : ℚ) (k r : ℕ) :
    ∏ i ∈ range r, (c * ((k : ℚ) - ((k + 1 + i : ℕ) : ℚ))) = (-c) ^ r * (r.factorial : ℚ) := by
  have : ∀ i ∈ range r, c * ((k : ℚ) - ((k + 1 + i : ℕ) : ℚ)) = (-c) * ((i : ℚ) + 1) := by
    intro i _
    push_cast; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast; rfl

theorem prod_ite (c : ℚ) (k r : ℕ) :
    ∏ j ∈ range (k + 1 + r), (if j = k then 1 else c * ((k : ℚ) - j)) =
      c ^ k * (k.factorial : ℚ) * ((-c) ^ r * (r.factorial : ℚ)) := by
  rw [prod_range_add, prod_range_succ, if_pos rfl, mul_one]
  congr 1
  · rw [← prod_left c k]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [if_neg (by omega)]
  · rw [← prod_right c k r]
    apply prod_congr rfl
    intro i _
    rw [if_neg (by omega)]

theorem weight_sub (m j k : ℕ) :
    sl2Weight m j - sl2Weight m k = 2 * ((k : ℚ) - j) := by
  unfold sl2Weight; ring

theorem weight_half_sub (m j k : ℕ) :
    sl2Weight m j / 2 - sl2Weight m k / 2 = 1 * ((k : ℚ) - j) := by
  unfold sl2Weight; ring

theorem tangent_raw (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k = 2 ^ k * (k.factorial : ℚ) *
      ((-2) ^ (2 * m + 1 - k) * ((2 * m + 1 - k).factorial : ℚ)) := by
  unfold tangentEuler
  rw [prodFin_eq, ← prod_ite]
  have h : 2 * m + 2 = k + 1 + (2 * m + 1 - k) := by omega
  rw [h]
  apply prod_congr rfl
  intro j _
  split_ifs
  · rfl
  · exact weight_sub m j k

theorem neg_one_pow_eq (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    (-1 : ℚ) ^ (2 * m + 1 - k) = (-1) ^ (k + 1) := by
  have h : (-1 : ℚ) ^ (2 * m + 1 - k) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add]
    have : 2 * m + 1 - k + (k + 1) = 2 * (m + 1) := by omega
    rw [this, pow_mul]; norm_num
  have h2 : ((-1 : ℚ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (2 * m + 1 - k)
      = (-1 : ℚ) ^ (2 * m + 1 - k) * ((-1) ^ (k + 1) * (-1) ^ (k + 1)) := by rw [h2, mul_one]
    _ = ((-1 : ℚ) ^ (2 * m + 1 - k) * (-1) ^ (k + 1)) * (-1) ^ (k + 1) := by ring
    _ = (-1) ^ (k + 1) := by rw [h, one_mul]

theorem tangent_formula (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m k =
      (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m + 1) * (fact k : ℚ) * (fact (2 * m + 1 - k) : ℚ) := by
  rw [tangent_raw m k hk, fact_eq, fact_eq, ← neg_one_pow_eq m k hk]
  have h2 : (2 : ℚ) ^ (2 * m + 1) = 2 ^ k * 2 ^ (2 * m + 1 - k) := by
    rw [← pow_add]; congr 1; omega
  rw [h2, neg_pow (2 : ℚ)]
  ring

theorem tangent_ne (m k : ℕ) (hk : k ≤ 2 * m + 1) : tangentEuler m k ≠ 0 := by
  rw [tangent_formula m k hk, fact_eq, fact_eq]
  have a := Nat.factorial_pos k
  have b := Nat.factorial_pos (2 * m + 1 - k)
  apply mul_ne_zero
  apply mul_ne_zero
  apply mul_ne_zero
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ (by norm_num)
  · exact_mod_cast a.ne'
  · exact_mod_cast b.ne'

theorem weight_refl (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    sl2Weight m (2 * m + 1 - k) = -sl2Weight m k := by
  unfold sl2Weight
  rw [Nat.cast_sub hk]
  push_cast; ring

theorem tangent_refl (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    tangentEuler m (2 * m + 1 - k) = -tangentEuler m k := by
  rw [tangent_formula m _ (by omega), tangent_formula m k hk]
  have e : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
  rw [e]
  have hs : (-1 : ℚ) ^ (2 * m + 1 - k + 1) = - (-1) ^ (k + 1) := by
    rw [pow_succ, neg_one_pow_eq m k hk]; ring
  rw [hs]
  ring

theorem residue_refl (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 2 * m + 1) :
    fixedPointResidue m (2 * m + 1 - k) = -fixedPointResidue m k := by
  unfold fixedPointResidue
  rw [weight_refl m k hk, tangent_refl m k hk]
  have he : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  rw [he.neg_pow, div_neg]

theorem part1 : Part1 := by
  intro m hm
  refine ⟨fun k hk => ⟨tangent_formula m k hk, tangent_ne m k hk⟩,
    fun k hk => ⟨weight_refl m k hk, tangent_refl m k hk⟩, ?_⟩
  unfold jkPositiveSum jkNegativeSum
  rw [sumFin_eq, sumFin_eq, ← sum_range_add]
  have h2 : m + 1 + (m + 1) = 2 * m + 2 := by omega
  rw [h2]
  set S := ∑ x ∈ range (2 * m + 2), fixedPointResidue m x with hS
  have : S = -S := by
    conv_lhs => rw [hS, ← sum_range_reflect]
    rw [hS, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have : 2 * m + 2 - 1 - j = 2 * m + 1 - j := by omega
    rw [this, residue_refl m j hm (by omega)]
  linarith

theorem part2 : Part2 := by
  intro m hm
  have hpow : (2 : ℚ) ^ (2 * m + 1) = 2 ^ (2 * m - 2) * 8 := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hpow' : (2 : ℚ) ^ (2 * m - 1) = 2 ^ (2 * m - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hp : (2 : ℚ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · unfold sl2IntersectionNumber jkPositiveSum kirwanBinomialFormula
    rw [sumFin_eq, sumFin_eq, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold fixedPointResidue
    rw [tangent_formula m k (by omega), hpow, hpow']
    have a : ((fact k : ℕ) : ℚ) ≠ 0 := by rw [fact_eq]; exact_mod_cast (Nat.factorial_pos k).ne'
    have b : ((fact (2 * m + 1 - k) : ℕ) : ℚ) ≠ 0 := by
      rw [fact_eq]; exact_mod_cast (Nat.factorial_pos _).ne'
    have s2 : ((-1 : ℚ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have s : ((-1 : ℚ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    generalize (-1 : ℚ) ^ (k + 1) = σ at s s2 ⊢
    field_simp
    linear_combination (-8 * sl2Weight m k ^ (2 * m - 2)) * s2
  · unfold sl2IntersectionNumber psl2IntersectionNumber jkPositiveSum
    rw [sumFin_eq, sumFin_eq, mul_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    unfold fixedPointResidue
    rw [tangent_raw m k (by omega), prodFin_eq]
    have h : 2 * m + 2 = k + 1 + (2 * m + 1 - k) := by omega
    have hq : ∏ j ∈ range (2 * m + 2),
        (if j = k then 1 else sl2Weight m j / 2 - sl2Weight m k / 2) =
        1 ^ k * (k.factorial : ℚ) * ((-1) ^ (2 * m + 1 - k) * ((2 * m + 1 - k).factorial : ℚ)) := by
      rw [← prod_ite, h]
      apply prod_congr rfl
      intro j _
      split_ifs
      · rfl
      · exact weight_half_sub m j k
    rw [hq]
    have h2 : (2 : ℚ) ^ (2 * m + 1) = 2 ^ k * 2 ^ (2 * m + 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [neg_pow (2 : ℚ), div_pow]
    have a : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have b : ((2 * m + 1 - k).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have s : ((-1 : ℚ) ^ (2 * m + 1 - k)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hk2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have hr2 : (2 : ℚ) ^ (2 * m + 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have key : (2 : ℚ) ^ k * 2 ^ (2 * m + 1 - k) = 2 ^ (2 * m - 2) * 8 := by rw [← h2, hpow]
    rw [one_pow, one_mul]
    field_simp
    linear_combination (sl2Weight m k ^ (2 * m - 2)) * key

theorem part3 : Part3 := by
  unfold Part3 weightedProjSelfIntersection sl2IntersectionNumber jkPositiveSum
    fixedPointResidue tangentEuler sl2Weight
  norm_num [sumFin, prodFin]

theorem part4 : Part4 := by
  unfold Part4 sl2IntersectionNumber jkPositiveSum fixedPointResidue tangentEuler sl2Weight
  norm_num [sumFin, prodFin]

end OMA.S_mo_373692.Pf

theorem OMA.solution : type_of% @OMA.S_mo_373692.main :=
  ⟨OMA.S_mo_373692.Pf.part1, OMA.S_mo_373692.Pf.part2, OMA.S_mo_373692.Pf.part3,
    OMA.S_mo_373692.Pf.part4⟩
