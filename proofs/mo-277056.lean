import OMAStatements.S_mo_277056

open OMA.S_mo_277056

namespace OMA.P_mo_277056

open Filter Finset
open scoped BigOperators Topology

noncomputable def T {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  ∑ x : Bits n, character S x * (if x j = true then 1 else 0)

lemma character_eq {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    character S x = ∏ i, (if i ∈ S ∧ x i = true then (-1 : ℝ) else 1) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, character]
  congr 2
  ext i
  simp

lemma ind_eq {n : ℕ} (j : Fin n) (x : Bits n) :
    (if x j = true then (1 : ℝ) else 0) =
      ∏ i, (if i = j then (if x i = true then (1 : ℝ) else 0) else 1) := by
  classical
  rw [Fintype.prod_ite_eq']

lemma T_eq {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    T S j = ∏ i, ((if i ∈ S then (-1 : ℝ) else 1) + (if i = j then 0 else 1)) := by
  classical
  have h : ∀ i : Fin n, ((if i ∈ S then (-1 : ℝ) else 1) + (if i = j then 0 else 1)) =
      ∑ b : Bool, (if i ∈ S ∧ b = true then (-1 : ℝ) else 1) *
        (if i = j then (if b = true then (1 : ℝ) else 0) else 1) := by
    intro i
    rw [Fintype.sum_bool]
    by_cases h1 : i ∈ S <;> by_cases h2 : i = j <;> simp [h1, h2]
  rw [Finset.prod_congr rfl (fun i _ => h i), Fintype.prod_sum, T]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [character_eq, ind_eq, ← Finset.prod_mul_distrib]

lemma T_zero {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (hS : 2 ≤ S.card) : T S j = 0 := by
  classical
  obtain ⟨k, hk, hkj⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) j
  rw [T_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hkj])

lemma T_single_ne {n : ℕ} (i j : Fin n) (h : j ≠ i) : T {i} j = 0 := by
  classical
  rw [T_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm h])

lemma T_single_self {m : ℕ} (i : Fin (m + 1)) : T {i} i = -(2 : ℝ) ^ m := by
  classical
  rw [T_eq]
  have h : ∀ l : Fin (m + 1), ((if l ∈ ({i} : Finset (Fin (m + 1))) then (-1 : ℝ) else 1) +
      (if l = i then 0 else 1)) = if l = i then -1 else 2 := by
    intro l
    by_cases hl : l = i <;> simp [hl]
    norm_num
  rw [Finset.prod_congr rfl (fun l _ => h l), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const]
  have h1 : (Finset.univ.filter fun l : Fin (m + 1) => l = i).card = 1 := by
    rw [Finset.filter_eq' Finset.univ i]; simp
  have h2 : (Finset.univ.filter fun l : Fin (m + 1) => ¬ l = i).card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun l => l = i)
    rw [h1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2]
  ring

lemma index_cast {n : ℕ} (x : Bits n) :
    (index x : ℝ) = ∑ j, (2 : ℝ) ^ j.val * (if x j = true then 1 else 0) := by
  unfold index
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

lemma measurement_eq {n : ℕ} (S : Finset (Fin n)) :
    measurement S = (∑ j, (2 : ℝ) ^ j.val * T S j) / ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  unfold measurement ramp
  congr 1
  have h1 : (∑ x : Bits n, character S x * ((index x : ℝ) / ((2 : ℝ) ^ n - 1))) =
      (∑ x : Bits n, character S x * (index x : ℝ)) / ((2 : ℝ) ^ n - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [h1]
  congr 1
  simp_rw [index_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma meas_zero {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card) : measurement S = 0 := by
  rw [measurement_eq]
  simp [T_zero S _ hS]

lemma meas_single {n : ℕ} (i : Fin n) :
    measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [measurement_eq]
  have hs : (∑ j, (2 : ℝ) ^ j.val * T {i} j) = (2 : ℝ) ^ i.val * (-(2 : ℝ) ^ m) := by
    rw [Finset.sum_eq_single i]
    · rw [T_single_self]
    · intro j _ hj
      rw [T_single_ne i j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  have hD : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [pow_succ] at hD ⊢
  field_simp

lemma card_small (n : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card).card = n + 1 := by
  classical
  have h : (Finset.univ.filter fun S : Finset (Fin n) => ¬ 2 ≤ S.card) =
      Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard_univ]
    omega
  rw [h, Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  · simp
    ring
  · rw [Finset.disjoint_left]
    intro S h0 h1
    rw [Finset.mem_powersetCard_univ] at h0 h1
    omega

lemma zf_eq (n : ℕ) (hn : 0 < n) : zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
  classical
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) =>
      S.Nonempty ∧ measurement S = 0) = Finset.univ.filter fun S => 2 ≤ S.card := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hm⟩
      by_contra hc
      have hpos := hne.card_pos
      have h1 : S.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [meas_single] at hm
      have hD : (0 : ℝ) < 2 ^ n - 1 := by
        have : (2 : ℝ) ≤ 2 ^ n := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have : -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) < 0 := by
        apply div_neg_of_neg_of_pos
        · have := pow_pos (by norm_num : (0 : ℝ) < 2) i.val
          linarith
        · linarith
      linarith
    · intro h
      refine ⟨?_, meas_zero S h⟩
      rw [← Finset.card_pos]
      omega
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
    (fun S => 2 ≤ S.card)
  rw [card_small, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  have hD : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hc : ((Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card : ℝ) =
      (2 : ℝ) ^ n - 1 - n := by
    have : ((Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card).card : ℝ) + (n + 1) =
        (2 : ℝ) ^ n := by
      exact_mod_cast htot
    linarith
  unfold zeroFraction
  rw [hfilt, hc]
  field_simp

end OMA.P_mo_277056

open OMA.P_mo_277056
theorem OMA.solution : type_of% @OMA.S_mo_277056.main := by
  refine ⟨fun n i => meas_single i, fun n S h => meas_zero S h, fun n hn => zf_eq n hn, ?_⟩
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    simpa using this
  have h2 : Filter.Tendsto (fun n : ℕ => 1 - ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h3 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h1.div h2 (by norm_num))
  rw [show (1 : ℝ) - 0 / (1 - 0) = 1 by norm_num] at h3
  refine h3.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [zf_eq n (by omega)]
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  have hD : (2 : ℝ) ^ n - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hE : (1 : ℝ) - (1 / 2) ^ n ≠ 0 := by
    rw [one_div_pow]
    intro h
    apply hD
    field_simp at h
    linarith
  simp only [Pi.div_apply]
  rw [one_div_pow] at hE ⊢
  congr 1
  field_simp
