import OMAStatements.S_mo_277056
import Mathlib
namespace OMA.M277056H
open OMA.S_mo_277056 Filter Topology

def flp {n : ℕ} (j : Fin n) (x : Bits n) : Bits n := Function.update x j (!x j)

theorem flp_flp {n : ℕ} (j : Fin n) (x : Bits n) : flp j (flp j x) = x := by
  funext i
  by_cases h : i = j
  · subst h; simp [flp]
  · simp [flp, Function.update_of_ne h]

def flpEquiv {n : ℕ} (j : Fin n) : Bits n ≃ Bits n where
  toFun := flp j
  invFun := flp j
  left_inv := flp_flp j
  right_inv := flp_flp j

theorem flp_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (x : Bits n) : flp j x i = x i := by
  simp [flp, Function.update_of_ne h]

theorem char_flp {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (x : Bits n) :
    character S (flp j x) = - character S x := by
  unfold character
  by_cases hx : x j = true
  · have e : S.filter (fun i => flp j x i = true) = (S.filter fun i => x i = true).erase j := by
      ext i
      by_cases h : i = j
      · subst h; simp [flp, hx]
      · simp [Finset.mem_erase, h, flp_ne h]
    have hm : j ∈ S.filter (fun i => x i = true) := Finset.mem_filter.mpr ⟨hj, hx⟩
    have hc := Finset.card_erase_add_one hm
    rw [e]
    rw [← hc, pow_succ]
    ring
  · have e : S.filter (fun i => flp j x i = true) = insert j (S.filter fun i => x i = true) := by
      ext i
      by_cases h : i = j
      · subst h; simp [flp, hx, hj]
      · simp [Finset.mem_insert, h, flp_ne h]
    have hm : j ∉ S.filter (fun i => x i = true) := by
      simp [hx]
    rw [e, Finset.card_insert_of_notMem hm, pow_succ]
    ring

theorem inner_zero {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hj : j ∈ S) (hij : i ≠ j) :
    ∑ x : Bits n, character S x * (if x i then (1:ℝ) else 0) = 0 := by
  set f : Bits n → ℝ := fun x => character S x * (if x i then (1:ℝ) else 0) with hf
  have h := (flpEquiv j).sum_comp f
  have h' : ∀ x, f ((flpEquiv j) x) = - f x := fun x => by
    simp only [f, flpEquiv, Equiv.coe_fn_mk, char_flp S j hj, flp_ne hij, neg_mul]
  rw [Finset.sum_congr rfl (fun x _ => h' x), Finset.sum_neg_distrib] at h
  show ∑ x, f x = 0
  linarith

theorem sum_bit {n : ℕ} (i : Fin n) :
    ∑ x : Bits n, (if x i then (1:ℝ) else 0) = 2 ^ n / 2 := by
  set f : Bits n → ℝ := fun x => if x i then (1:ℝ) else 0 with hf
  have h := (flpEquiv i).sum_comp f
  have h' : ∀ x, f ((flpEquiv i) x) = 1 - f x := fun x => by
    cases hx : x i <;> simp [flpEquiv, flp, hx, f]
  rw [Finset.sum_congr rfl (fun x _ => h' x), Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  push_cast at h
  show ∑ x, f x = _
  linarith

theorem meas_eq {n : ℕ} (S : Finset (Fin n)) :
    measurement S = (∑ i : Fin n, (2:ℝ) ^ i.val *
      ∑ x : Bits n, character S x * (if x i then (1:ℝ) else 0)) / ((2:ℝ) ^ n - 1) / 2 ^ n := by
  unfold measurement
  congr 1
  have hx : ∀ x : Bits n, character S x * ramp x =
      ∑ i : Fin n, (2:ℝ) ^ i.val * (character S x * (if x i then (1:ℝ) else 0)) /
        ((2:ℝ) ^ n - 1) := by
    intro x
    unfold ramp index
    push_cast
    rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]

theorem part2 (n : ℕ) (S : Finset (Fin n)) (hS : 2 ≤ S.card) : measurement S = 0 := by
  rw [meas_eq]
  have : ∀ i : Fin n, (2:ℝ) ^ i.val *
      ∑ x : Bits n, character S x * (if x i then (1:ℝ) else 0) = 0 := by
    intro i
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
    rw [inner_zero S i j hj (Ne.symm hji), mul_zero]
  rw [Finset.sum_eq_zero fun i _ => this i]
  simp

theorem part1 (n : ℕ) (i : Fin n) :
    measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
  rw [meas_eq]
  have hs : ∀ k : Fin n, (2:ℝ) ^ k.val *
      ∑ x : Bits n, character {i} x * (if x k then (1:ℝ) else 0) =
      if k = i then -(2:ℝ) ^ i.val * (2 ^ n / 2) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl]
      have : ∀ x : Bits n, character {k} x * (if x k then (1:ℝ) else 0) =
          -(if x k then (1:ℝ) else 0) := by
        intro x
        unfold character
        cases hx : x k <;> simp [Finset.filter_singleton, hx]
      simp only [this, Finset.sum_neg_distrib, sum_bit]
      ring
    · rw [if_neg hk, inner_zero {i} k i (Finset.mem_singleton_self i) hk, mul_zero]
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hn : (1:ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by have := i.pos; omega)
  have h1 : (2:ℝ) ^ n - 1 ≠ 0 := by linarith
  have h2 : (2:ℝ) ^ n ≠ 0 := by positivity
  field_simp
  try ring

theorem nonzero_single (n : ℕ) (i : Fin n) : measurement ({i} : Finset (Fin n)) ≠ 0 := by
  rw [part1]
  have hn : (1:ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by have := i.pos; omega)
  have h1 : (2:ℝ) ^ n - 1 ≠ 0 := by linarith
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (mul_ne_zero two_ne_zero h1)

theorem key (n : ℕ) (S : Finset (Fin n)) : (S.Nonempty ∧ measurement S = 0) ↔ 2 ≤ S.card := by
  constructor
  · rintro ⟨hne, h0⟩
    by_contra hc
    push Not at hc
    have : S.card = 1 := by have := hne.card_pos; omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp this
    exact nonzero_single n i h0
  · intro h
    exact ⟨Finset.card_pos.mp (by omega), part2 n S h⟩

theorem card2 (n : ℕ) :
    ((Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)).card : ℝ) = 2 ^ n - 1 - n := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun S => 2 ≤ S.card)
  have hneg : (Finset.univ.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card)) =
      Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hdisj : Disjoint (Finset.powersetCard 0 (Finset.univ : Finset (Fin n)))
      (Finset.powersetCard 1 Finset.univ) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega
  rw [hneg, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at htot
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at htot
  have : ((Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)).card : ℝ) + (1 + n) =
      2 ^ n := by exact_mod_cast htot
  linarith

theorem part3 (n : ℕ) (hn : 0 < n) : zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
  have hp : (1:ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have h1 : (2:ℝ) ^ n - 1 ≠ 0 := by linarith
  have hc : ((Finset.univ.filter fun S : Finset (Fin n) =>
      S.Nonempty ∧ measurement S = 0).card : ℝ) = 2 ^ n - 1 - n := by
    rw [← card2 n]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key n S
  unfold zeroFraction
  convert congrArg (· / ((2:ℝ) ^ n - 1)) hc using 2
  · field_simp
    try ring

end OMA.M277056H

open OMA.S_mo_277056 OMA.M277056H Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_277056.main := by
  refine ⟨part1, part2, part3, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) / ((2 : ℝ) ^ n - 1)) atTop (𝓝 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
    simp only [pow_one] at h
    have h2 := h.const_mul 2
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (1:ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
      apply div_nonneg (by positivity) (by linarith)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (2:ℝ) ≤ 2 ^ n := by
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      have hpos : (0:ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ (by linarith)]
      have e : 2 * ((n:ℝ) / 2 ^ n) * (2 ^ n - 1) = 2 * n - 2 * n / 2 ^ n := by
        field_simp
      rw [e]
      have : 2 * (n:ℝ) / 2 ^ n ≤ n := by
        rw [div_le_iff₀ hpos]
        have : (0:ℝ) ≤ n := by positivity
        nlinarith
      linarith
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub hlim
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (part3 n hn).symm
