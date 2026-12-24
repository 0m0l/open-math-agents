import OMAStatements.S_mo_52534
import Mathlib

theorem powsum (p : ℕ) [Fact p.Prime] (k : ℕ) (hk0 : 0 < k) (hk : k < 2 * (p - 1)) :
    ∑ x : ZMod p, x ^ k = if k = p - 1 then -1 else 0 := by
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  have hp := (Fact.out : p.Prime).two_le
  split_ifs with h
  · subst h
    have : ∀ x : ZMod p, x ^ (p - 1) = if x = 0 then 0 else 1 := by
      intro x
      split_ifs with hx
      · subst hx; exact zero_pow (by omega)
      · exact ZMod.pow_card_sub_one_eq_one hx
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    have : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
      rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hc]
    rw [this, Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  · rcases lt_or_gt_of_ne h with h1 | h1
    · exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [hc]; exact h1)
    · have : ∀ x : ZMod p, x ^ k = x ^ (k - (p - 1)) := by
        intro x
        by_cases hx : x = 0
        · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
        · have : k = (k - (p - 1)) + (p - 1) := by omega
          conv_lhs => rw [this, pow_add, ZMod.pow_card_sub_one_eq_one hx, mul_one]
      simp only [this]
      exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rw [hc]; omega)

theorem count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (f : ZMod p → ZMod p) :
    (((Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = f xy.1)).card : ℕ) : ZMod p) =
      ∑ x : ZMod p, (f x ^ (p / 2) + 1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 := quadraticChar_card_sqrts hF (f x)
  have h2 := quadraticChar_eq_pow_of_char_ne_two' hF (f x)
  rw [ZMod.card] at h2
  rw [← h2]
  have h3 : ((((Finset.univ.filter (fun y : ZMod p => y ^ 2 = f x)).card : ℤ)) : ZMod p) =
      (((quadraticChar (ZMod p) (f x) + 1 : ℤ)) : ZMod p) := by
    rw [← h1, Set.toFinset_ofPred]
  push_cast at h3
  rw [← h3, Finset.card_filter]
  push_cast
  rfl

theorem expand (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (l : ZMod p) :
    ∑ x : ZMod p, (x * (x - 1) * (x - l)) ^ (p / 2) =
      -((-1) ^ ((p - 1) / 2) *
        ∑ i ∈ Finset.range ((p - 1) / 2 + 1), (((p - 1) / 2).choose i : ZMod p) ^ 2 * l ^ i) := by
  have hp := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set m := (p - 1) / 2 with hm
  have hpm : p / 2 = m := by omega
  have hm1 : 1 ≤ m := by omega
  have hpm2 : p - 1 = 2 * m := by omega
  rw [hpm]
  have e : ∀ x : ZMod p, (x * (x - 1) * (x - l)) ^ m =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        ((-1) ^ (m - i) * (m.choose i : ZMod p) * (-l) ^ (m - j) * (m.choose j : ZMod p)) *
          x ^ (m + i + j) := by
    intro x
    rw [mul_pow, mul_pow, sub_eq_add_neg, sub_eq_add_neg, add_pow, add_pow, mul_assoc, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, pow_add]; ring
  simp only [e]
  have sw : ∀ F : ℕ → ℕ → ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), F i j x =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), ∑ x : ZMod p, F i j x := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [sw]
  simp only [← Finset.mul_sum]
  have ps : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      ∑ x : ZMod p, x ^ (m + i + j) = if j = m - i then -1 else 0 := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [powsum p _ (by omega) (by omega)]
    by_cases h : j = m - i
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => by rw [ps i hi j hj]))]
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) (m - i), if_pos (Finset.mem_range.2 (by omega))]
  rw [Nat.choose_symm (by omega), show m - (m - i) = i by omega, neg_pow l]
  have : ((-1 : ZMod p) ^ (m - i)) * (-1) ^ i = (-1) ^ m := by
    rw [← pow_add, show m - i + i = m by omega]
  linear_combination (-1 : ZMod p) * (↑(m.choose i) * ↑(m.choose i) * l ^ i : ZMod p) * this

theorem chooseRel (p : ℕ) [Fact p.Prime] (m : ℕ) (hpm : p = 2 * m + 1) :
    ∀ i ≤ m, (m.choose i : ZMod p) * (-4) ^ i = ((2 * i).choose i : ZMod p) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h0 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hpm, ZMod.natCast_self]
    push_cast at hp0
    have c1 := Nat.choose_succ_right_eq m i
    have c2 := Nat.succ_mul_centralBinom_succ i
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at c2
    have c1' : ((m.choose (i + 1) : ℕ) : ZMod p) * ((i + 1 : ℕ) : ZMod p) =
        (m.choose i : ZMod p) * ((m : ZMod p) - i) := by
      rw [← Nat.cast_mul, c1, Nat.cast_mul, Nat.cast_sub (by omega)]
    have c2' : ((i + 1 : ℕ) : ZMod p) * ((2 * (i + 1)).choose (i + 1) : ZMod p) =
        2 * (2 * i + 1) * ((2 * i).choose i : ZMod p) := by
      have := congrArg (fun n : ℕ => (n : ZMod p)) c2
      push_cast at this ⊢
      exact this
    have ih' := ih (by omega)
    apply mul_left_cancel₀ h0
    rw [c2', ← ih']
    push_cast at c1' ⊢
    linear_combination (-4 : ZMod p) ^ (i + 1) * c1' + (-2 * (-4) ^ i * (m.choose i : ZMod p)) * hp0

theorem OMA.solution : type_of% @OMA.S_mo_52534.main := by
  intro p _ hp2 l
  have hp := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h16 : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have key : ∀ i ∈ Finset.range ((p - 1) / 2 + 1),
      ((2 * i).choose i : ZMod p) ^ 2 / 16 ^ i * l ^ i =
        (((p - 1) / 2).choose i : ZMod p) ^ 2 * l ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← chooseRel p ((p - 1) / 2) (by omega) i (by omega)]
    have : ((-4 : ZMod p) ^ i) ^ 2 = 16 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, this, mul_div_assoc, div_self (pow_ne_zero _ h16), mul_one]
  rw [Finset.sum_congr rfl key]
  rw [Nat.cast_add, Nat.cast_one, count p hp2 (fun x => x * (x - 1) * (x - l)),
    Finset.sum_add_distrib, expand p hp2 l]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ZMod.natCast_self, add_zero]
  ring
