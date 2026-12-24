import OMAReductions.R_mse_3198101_R2_H2_R1
import Mathlib

namespace Mse3198101H1

open OMA.S_mse_3198101 (IsPalindrome10)

private lemma digit_getElem_eq_div_mod (n i : ℕ) (hi : i < (Nat.digits 10 n).length) :
    (Nat.digits 10 n)[i] = n / 10 ^ i % 10 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => simp at hi
    | succ m =>
      simp [Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos m)]
  | succ i ih =>
    cases n with
    | zero => simp at hi
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hdef : Nat.digits 10 (m + 1) = (m + 1) % 10 :: Nat.digits 10 ((m + 1) / 10) :=
        Nat.digits_def' (by decide : 1 < 10) hpos
      have hi' : i < (Nat.digits 10 ((m + 1) / 10)).length := by
        rw [hdef, List.length_cons] at hi; omega
      have hget : (Nat.digits 10 (m + 1))[i + 1] = (Nat.digits 10 ((m + 1) / 10))[i] := by
        simp [hdef]
      rw [hget, ih ((m + 1) / 10) hi', Nat.div_div_eq_div_mul, ← pow_succ']

private lemma palindrome_digit (n i : ℕ) (hpal : IsPalindrome10 n)
    (hi : i < (Nat.digits 10 n).length) :
    (Nat.digits 10 n)[i] =
      (Nat.digits 10 n)[(Nat.digits 10 n).length - 1 - i]'(by omega) := by
  have hrev : (Nat.digits 10 n).reverse = Nat.digits 10 n := hpal
  have hi_rev : i < (Nat.digits 10 n).reverse.length := by simpa using hi
  have h1 : (Nat.digits 10 n).reverse[i]'hi_rev = (Nat.digits 10 n)[i]'hi := by
    simp [hrev]
  rw [List.getElem_reverse] at h1
  exact h1.symm

private lemma digits_len_eq_of_bounds {n m : ℕ} (hlo : 10 ^ m ≤ n) (hhi : n < 10 ^ (m + 1)) :
    (Nat.digits 10 n).length = m + 1 := by
  have hne : n ≠ 0 := by
    have : 0 < 10 ^ m := by positivity
    omega
  have h1 : (Nat.digits 10 n).length ≤ m + 1 := by
    by_contra h
    push Not at h
    have hge := Nat.base_pow_length_digits_le 10 n (by decide) hne
    have hpow : 10 ^ (m + 2) ≤ 10 ^ (Nat.digits 10 n).length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h10 : 10 ^ (m + 2) = 10 * 10 ^ (m + 1) := by rw [pow_succ']
    omega
  have h2 : m + 1 ≤ (Nat.digits 10 n).length := by
    by_contra h
    push Not at h
    have hlt := Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := n)
    have hpow : 10 ^ (Nat.digits 10 n).length ≤ 10 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

private lemma ofDigits_eq_sum (L : List ℕ) :
    Nat.ofDigits 10 L = ∑ i : Fin L.length, L[i.val] * 10 ^ i.val := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [Nat.ofDigits_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      mul_one, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_succ, ih]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

private lemma ge_two_digits (n i j : ℕ) (hi : i < (Nat.digits 10 n).length)
    (hj : j < (Nat.digits 10 n).length) (hij : i ≠ j) :
    (Nat.digits 10 n)[i] * 10 ^ i + (Nat.digits 10 n)[j] * 10 ^ j ≤ n := by
  have hof : n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits 10 n).symm
  conv_rhs => rw [hof, ofDigits_eq_sum]
  let fi : Fin (Nat.digits 10 n).length := ⟨i, hi⟩
  let fj : Fin (Nat.digits 10 n).length := ⟨j, hj⟩
  have hne : fi ≠ fj := fun h => hij (congrArg Fin.val h)
  have hsub : ({fi, fj} : Finset (Fin (Nat.digits 10 n).length)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset
    (f := fun x : Fin (Nat.digits 10 n).length => (Nat.digits 10 n)[x.val] * 10 ^ x.val) hsub
  simpa [Finset.sum_pair hne, fi, fj] using hle

private lemma eq_two_digits_of_middle_zero (n : ℕ) (hlen : 2 ≤ (Nat.digits 10 n).length)
    (hmid : ∀ i, 1 ≤ i → (hi : i < (Nat.digits 10 n).length - 1) → (Nat.digits 10 n)[i]'(by omega) = 0) :
    n = (Nat.digits 10 n)[0]'(by omega) +
        (Nat.digits 10 n)[(Nat.digits 10 n).length - 1]'(by omega) * 10 ^ ((Nat.digits 10 n).length - 1) := by
  have hof : n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits 10 n).symm
  conv_lhs => rw [hof, ofDigits_eq_sum]
  let f0 : Fin (Nat.digits 10 n).length := ⟨0, by omega⟩
  let fl : Fin (Nat.digits 10 n).length := ⟨(Nat.digits 10 n).length - 1, by omega⟩
  have hne : f0 ≠ fl := by intro h; have := congrArg Fin.val h; simp [f0, fl] at this; omega
  have hsplit := Finset.sum_subset (Finset.subset_univ ({f0, fl} : Finset (Fin (Nat.digits 10 n).length)))
    (f := fun x : Fin (Nat.digits 10 n).length => (Nat.digits 10 n)[x.val] * 10 ^ x.val)
  rw [← hsplit]
  · simp [Finset.sum_pair hne, f0, fl]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h1 : x.val ≠ 0 := fun h => hx.1 (Fin.ext h)
    have h2 : x.val ≠ (Nat.digits 10 n).length - 1 := fun h => hx.2 (Fin.ext h)
    have hlt := x.isLt
    rw [hmid x.val (by omega) (by omega), zero_mul]

private lemma mod_ten_pow_eq_three (n t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ (Nat.digits 10 n).length)
    (h0 : (Nat.digits 10 n)[0]'(by omega) = 3)
    (hzero : ∀ i, 1 ≤ i → (hi : i < t) → (Nat.digits 10 n)[i]'(by omega) = 0) :
    n % 10 ^ t = 3 := by
  have hof : n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits 10 n).symm
  rw [hof, ofDigits_eq_sum]
  have hsplit : (∑ i : Fin (Nat.digits 10 n).length, (Nat.digits 10 n)[i.val] * 10 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => x.val < t),
        (Nat.digits 10 n)[i.val] * 10 ^ i.val) +
      (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => ¬ x.val < t),
        (Nat.digits 10 n)[i.val] * 10 ^ i.val) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlow : (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => x.val < t),
      (Nat.digits 10 n)[i.val] * 10 ^ i.val) = 3 := by
    let f0 : Fin (Nat.digits 10 n).length := ⟨0, by omega⟩
    have hf0 : f0 ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => x.val < t) := by
      simp [f0]; omega
    rw [← Finset.add_sum_erase _ _ hf0]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => x.val < t)).erase f0,
        (Nat.digits 10 n)[x.val] * 10 ^ x.val = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ f0 := (Finset.mem_erase.mp hx).1
      have hlt : x.val < t := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
      have hpos : 1 ≤ x.val := by
        have : x.val ≠ 0 := fun hz => hne (Fin.ext hz)
        omega
      rw [hzero x.val hpos hlt, zero_mul]
    rw [hrest, add_zero]
    simp [f0, h0]
  have hhi : 10 ^ t ∣ ∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 n).length => ¬ x.val < t),
      (Nat.digits 10 n)[i.val] * 10 ^ i.val := by
    apply Finset.dvd_sum
    intro x hx
    have hge : t ≤ x.val := by
      have := (Finset.mem_filter.mp hx).2
      omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow 10 hge) _
  obtain ⟨q, hq⟩ := hhi
  rw [hlow, hq, Nat.add_mul_mod_self_left]
  have h3lt : 3 < 10 ^ t := lt_of_lt_of_le (by decide : 3 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) ht1)
  exact Nat.mod_eq_of_lt h3lt

private lemma sum_nine_mul_ten_pow (r : ℕ) : (∑ i ∈ Finset.range r, 9 * 10 ^ i) + 1 = 10 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma upper_bound_of_top_digits (m k t : ℕ) (ht1 : 1 ≤ t) (htk : t ≤ k)
    (hlen : (Nat.digits 10 m).length = k)
    (htop : (Nat.digits 10 m)[k - 1]'(by omega) = 9)
    (hzeros : ∀ i, 1 ≤ i → (hi : i < t) → (Nat.digits 10 m)[k - 1 - i]'(by omega) = 0) :
    m < 9 * 10 ^ (k - 1) + 10 ^ (k - t) := by
  have hof : m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
  rw [hof, ofDigits_eq_sum]
  have hsplit : (∑ i : Fin (Nat.digits 10 m).length, (Nat.digits 10 m)[i.val] * 10 ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => x.val < k - t),
        (Nat.digits 10 m)[i.val] * 10 ^ i.val) +
      (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => ¬ x.val < k - t),
        (Nat.digits 10 m)[i.val] * 10 ^ i.val) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhi : (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => ¬ x.val < k - t),
      (Nat.digits 10 m)[i.val] * 10 ^ i.val) = 9 * 10 ^ (k - 1) := by
    let flast : Fin (Nat.digits 10 m).length := ⟨k - 1, by omega⟩
    have hflast : flast ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => ¬ x.val < k - t) := by
      simp [flast]; omega
    rw [← Finset.add_sum_erase _ _ hflast]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => ¬ x.val < k - t)).erase flast,
        (Nat.digits 10 m)[x.val] * 10 ^ x.val = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ flast := (Finset.mem_erase.mp hx).1
      have hge : k - t ≤ x.val := by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        omega
      have hxlt : x.val < k - 1 := by
        have : x.val ≠ k - 1 := fun he => hne (Fin.ext he)
        have := x.isLt
        omega
      have hdig : (Nat.digits 10 m)[x.val] = 0 := by
        have hz := hzeros (k - 1 - x.val) (by omega) (by omega)
        have hidx : k - 1 - (k - 1 - x.val) = x.val := by omega
        simpa [hidx] using hz
      rw [hdig, zero_mul]
    rw [hrest, add_zero]
    simp [flast, htop]
  have hlow : (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => x.val < k - t),
      (Nat.digits 10 m)[i.val] * 10 ^ i.val) < 10 ^ (k - t) := by
    have hdig9 : ∀ x : Fin (Nat.digits 10 m).length, (Nat.digits 10 m)[x.val] ≤ 9 := fun x => by
      have hlt := Nat.digits_lt_base (b := 10) (by decide) (List.getElem_mem x.isLt)
      omega
    have hle1 : (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => x.val < k - t),
        (Nat.digits 10 m)[i.val] * 10 ^ i.val) ≤
        ∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => x.val < k - t),
        9 * 10 ^ i.val :=
      Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hdig9 x)
    have heq2 : (∑ i ∈ Finset.univ.filter (fun x : Fin (Nat.digits 10 m).length => x.val < k - t),
        9 * 10 ^ i.val) = ∑ i ∈ Finset.range (k - t), 9 * 10 ^ i := by
      refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy; exact Fin.ext hxy
      · intro i hi
        have hilt : i < k - t := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, by simp [hilt], rfl⟩
    have hsum9 := sum_nine_mul_ten_pow (k - t)
    omega
  omega

private theorem diag_lt_ten (a : ℕ) (ha : a.Prime) (hpal : IsPalindrome10 a)
    (hno1 : 1 ∉ Nat.digits 10 a) (hpal2 : IsPalindrome10 (a * a))
    (hodd : Odd (Nat.digits 10 a).length) (hodd2 : Odd (Nat.digits 10 (a * a)).length) :
    a < 10 := by
  by_contra hge10
  push Not at hge10
  set k := (Nat.digits 10 a).length with hk_def
  have hk2 : 2 ≤ k := by
    by_contra h
    push Not at h
    have hlt : a < 10 ^ k := Nat.lt_base_pow_length_digits (b := 10) (by decide) (m := a)
    have hpow : 10 ^ k ≤ 10 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk3 : 3 ≤ k := by
    rcases hodd with ⟨m, hm⟩
    omega
  have ha_ne0 : a ≠ 0 := by omega
  have hhi_a : a < 10 ^ k := Nat.lt_base_pow_length_digits (b := 10) (by decide)
  have hd0 : (Nat.digits 10 a)[0]'(by omega) = a % 10 := by
    simpa using digit_getElem_eq_div_mod a 0 (by omega)
  have hd_last : (Nat.digits 10 a)[k - 1]'(by omega) = a % 10 := by
    have hp := palindrome_digit a 0 hpal (by omega)
    simpa [hk_def, hd0] using hp.symm
  have hd_ne0 : a % 10 ≠ 0 := by
    intro h
    have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    rcases ha.eq_one_or_self_of_dvd 2 h2 with h1 | h2e <;> omega
  have hd_ne1 : a % 10 ≠ 1 := by
    intro h
    have hmem : (Nat.digits 10 a)[0]'(by omega) ∈ Nat.digits 10 a := List.getElem_mem (by omega)
    rw [hd0, h] at hmem
    exact hno1 hmem
  have hd_odd : a % 2 ≠ 0 := by
    intro h
    have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero h
    rcases ha.eq_one_or_self_of_dvd 2 h2 with h1 | h2e <;> omega
  have hd_ne5 : a % 5 ≠ 0 := by
    intro h
    have h5 : 5 ∣ a := Nat.dvd_of_mod_eq_zero h
    rcases ha.eq_one_or_self_of_dvd 5 h5 with h1 | h5e <;> omega
  have hd_cases : a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 9 := by omega
  have ha_ge_d : (a % 10) * 10 ^ (k - 1) ≤ a := by
    have h2 := ge_two_digits a 0 (k - 1) (by omega) (by omega) (by omega)
    rw [hd_last] at h2
    omega
  have hd3 : a % 10 = 3 := by
    rcases hd_cases with h3 | h7 | h9
    · exact h3
    · exfalso
      have ha7 : 7 * 10 ^ (k - 1) ≤ a := by rwa [h7] at ha_ge_d
      have hsq_lo : 10 ^ (2 * k - 1) ≤ a * a := by
        have h1 : 49 * 10 ^ (2 * k - 2) ≤ a * a := by
          calc 49 * 10 ^ (2 * k - 2) = (7 * 10 ^ (k - 1)) * (7 * 10 ^ (k - 1)) := by
                rw [show 2 * k - 2 = (k - 1) + (k - 1) by omega, pow_add]; ring
            _ ≤ a * a := Nat.mul_le_mul ha7 ha7
        have h2 : 10 ^ (2 * k - 1) = 10 * 10 ^ (2 * k - 2) := by
          rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']
        omega
      have hsq_hi : a * a < 10 ^ (2 * k) := by
        calc a * a < 10 ^ k * 10 ^ k := Nat.mul_lt_mul'' hhi_a hhi_a
          _ = 10 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
      have hlen2 : (Nat.digits 10 (a * a)).length = 2 * k := by
        have h := digits_len_eq_of_bounds (n := a * a) (m := 2 * k - 1) hsq_lo (by rwa [show 2 * k - 1 + 1 = 2 * k by omega])
        omega
      rw [hlen2] at hodd2
      rcases hodd2 with ⟨m, hm⟩
      omega
    · exfalso
      have ha9 : 9 * 10 ^ (k - 1) ≤ a := by rwa [h9] at ha_ge_d
      have hsq_lo : 10 ^ (2 * k - 1) ≤ a * a := by
        have h1 : 81 * 10 ^ (2 * k - 2) ≤ a * a := by
          calc 81 * 10 ^ (2 * k - 2) = (9 * 10 ^ (k - 1)) * (9 * 10 ^ (k - 1)) := by
                rw [show 2 * k - 2 = (k - 1) + (k - 1) by omega, pow_add]; ring
            _ ≤ a * a := Nat.mul_le_mul ha9 ha9
        have h2 : 10 ^ (2 * k - 1) = 10 * 10 ^ (2 * k - 2) := by
          rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']
        omega
      have hsq_hi : a * a < 10 ^ (2 * k) := by
        calc a * a < 10 ^ k * 10 ^ k := Nat.mul_lt_mul'' hhi_a hhi_a
          _ = 10 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
      have hlen2 : (Nat.digits 10 (a * a)).length = 2 * k := by
        have h := digits_len_eq_of_bounds (n := a * a) (m := 2 * k - 1) hsq_lo (by rwa [show 2 * k - 1 + 1 = 2 * k by omega])
        omega
      rw [hlen2] at hodd2
      rcases hodd2 with ⟨m, hm⟩
      omega
  -- Now a % 10 = 3, so 3 * 10^(k-1) ≤ a < 10^k, and len(a*a) must be 2*k - 1
  have ha3 : 3 * 10 ^ (k - 1) ≤ a := by rwa [hd3] at ha_ge_d
  have hsq_lo : 10 ^ (2 * k - 2) ≤ a * a := by
    have h1 : 9 * 10 ^ (2 * k - 2) ≤ a * a := by
      calc 9 * 10 ^ (2 * k - 2) = (3 * 10 ^ (k - 1)) * (3 * 10 ^ (k - 1)) := by
            rw [show 2 * k - 2 = (k - 1) + (k - 1) by omega, pow_add]; ring
        _ ≤ a * a := Nat.mul_le_mul ha3 ha3
    omega
  have hsq_hi : a * a < 10 ^ (2 * k) := by
    calc a * a < 10 ^ k * 10 ^ k := Nat.mul_lt_mul'' hhi_a hhi_a
      _ = 10 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
  have hlen2 : (Nat.digits 10 (a * a)).length = 2 * k - 1 := by
    by_cases hlt : a * a < 10 ^ (2 * k - 1)
    · have h := digits_len_eq_of_bounds (n := a * a) (m := 2 * k - 2) hsq_lo (by rwa [show 2 * k - 2 + 1 = 2 * k - 1 by omega])
      omega
    · push Not at hlt
      have h := digits_len_eq_of_bounds (n := a * a) (m := 2 * k - 1) hlt (by rwa [show 2 * k - 1 + 1 = 2 * k by omega])
      rw [show 2 * k - 1 + 1 = 2 * k by omega] at h
      rw [h] at hodd2
      rcases hodd2 with ⟨m, hm⟩
      omega
  -- Check if any middle digit of a is nonzero
  let S := (Finset.Ioo 0 (k - 1)).filter (fun i => (Nat.digits 10 a)[i]! ≠ 0)
  by_cases hS : S.Nonempty
  · let t := S.min' hS
    have ht_mem : t ∈ S := Finset.min'_mem S hS
    have ht_ioo : t ∈ Finset.Ioo 0 (k - 1) := (Finset.mem_filter.mp ht_mem).1
    have ht1 : 1 ≤ t := by have := (Finset.mem_Ioo.mp ht_ioo).1; omega
    have htk : t < k - 1 := (Finset.mem_Ioo.mp ht_ioo).2
    have ht_ne0 : (Nat.digits 10 a)[t]'(by omega) ≠ 0 := by
      have hne := (Finset.mem_filter.mp ht_mem).2
      simpa [show t < (Nat.digits 10 a).length by omega] using hne
    have ht_ne1 : (Nat.digits 10 a)[t]'(by omega) ≠ 1 := by
      intro h1
      have hmem : (Nat.digits 10 a)[t]'(by omega) ∈ Nat.digits 10 a := List.getElem_mem (by omega)
      rw [h1] at hmem
      exact hno1 hmem
    have ht_ge2 : 2 ≤ (Nat.digits 10 a)[t]'(by omega) := by omega
    have hzeros_a : ∀ i, 1 ≤ i → (hi : i < t) → (Nat.digits 10 a)[i]'(by omega) = 0 := by
      intro i hi1 hit
      by_contra hne
      have hi_mem : i ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa [show i < (Nat.digits 10 a).length by omega] using hne
      have hle := Finset.min'_le S i hi_mem
      omega
    have ha_mod : a % 10 ^ t = 3 :=
      mod_ten_pow_eq_three a t ht1 (by omega) (by rw [hd0, hd3]) hzeros_a
    have hsq_mod : (a * a) % 10 ^ t = 9 := by
      rw [Nat.mul_mod, ha_mod]
      have h9lt : 9 < 10 ^ t := lt_of_lt_of_le (by decide : 9 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) ht1)
      exact Nat.mod_eq_of_lt h9lt
    have hsq_d0 : (Nat.digits 10 (a * a))[0]'(by omega) = 9 := by
      rw [digit_getElem_eq_div_mod, pow_zero, Nat.div_one]
      have h10 : 10 ∣ 10 ^ t := dvd_pow_self 10 (by omega)
      have := congrArg (· % 10) hsq_mod
      rwa [Nat.mod_mod_of_dvd _ h10] at this
    have hsq_zeros : ∀ i, 1 ≤ i → (hi : i < t) → (Nat.digits 10 (a * a))[i]'(by omega) = 0 := by
      intro i hi1 hit
      rw [digit_getElem_eq_div_mod]
      have hdvd : 10 ^ (i + 1) ∣ 10 ^ t := pow_dvd_pow 10 (by omega)
      have hmod_i : (a * a) % 10 ^ (i + 1) = 9 := by
        have := congrArg (· % 10 ^ (i + 1)) hsq_mod
        rw [Nat.mod_mod_of_dvd _ hdvd] at this
        have h9lt : 9 < 10 ^ (i + 1) := lt_of_lt_of_le (by decide : 9 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        rwa [Nat.mod_eq_of_lt h9lt] at this
      have hdiv_eq : (a * a) / 10 ^ i % 10 = ((a * a) % 10 ^ (i + 1)) / 10 ^ i := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hdiv_eq, hmod_i]
      have h10i : 9 < 10 ^ i := lt_of_lt_of_le (by decide : 9 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) hi1)
      exact Nat.div_eq_of_lt h10i
    have hsq_top : (Nat.digits 10 (a * a))[2 * k - 1 - 1]'(by omega) = 9 := by
      have hp := palindrome_digit (a * a) 0 hpal2 (by omega)
      simpa [hlen2, hsq_d0] using hp.symm
    have hsq_top_zeros : ∀ i, 1 ≤ i → (hi : i < t) → (Nat.digits 10 (a * a))[2 * k - 1 - 1 - i]'(by omega) = 0 := by
      intro i hi1 hit
      have hp := palindrome_digit (a * a) i hpal2 (by omega)
      simpa [hlen2, hsq_zeros i hi1 hit] using hp.symm
    have hsq_upper : a * a < 9 * 10 ^ (2 * k - 2) + 10 ^ (2 * k - 1 - t) := by
      have hu := upper_bound_of_top_digits (a * a) (2 * k - 1) t ht1 (by omega) hlen2 hsq_top hsq_top_zeros
      simpa [show 2 * k - 1 - 1 = 2 * k - 2 by omega] using hu
    -- Lower bound on a from palindrome digit k - 1 - t ≥ 2 and digit k - 1 = 3
    have hdig_sym : (Nat.digits 10 a)[k - 1 - t]'(by omega) = (Nat.digits 10 a)[t]'(by omega) := by
      have hp := palindrome_digit a t hpal (by omega)
      simpa [hk_def] using hp.symm
    have ha_lower : 3 * 10 ^ (k - 1) + 2 * 10 ^ (k - 1 - t) ≤ a := by
      have h2 := ge_two_digits a (k - 1) (k - 1 - t) (by omega) (by omega) (by omega)
      rw [hd_last, hd3, hdig_sym] at h2
      have hmul : 2 * 10 ^ (k - 1 - t) ≤ (Nat.digits 10 a)[t]'(by omega) * 10 ^ (k - 1 - t) :=
        Nat.mul_le_mul_right _ ht_ge2
      omega
    have hsq_lower : 9 * 10 ^ (2 * k - 2) + 12 * 10 ^ (2 * k - 2 - t) ≤ a * a := by
      have hmul := Nat.mul_le_mul ha_lower ha_lower
      have hexp1 : 10 ^ (k - 1) * 10 ^ (k - 1) = 10 ^ (2 * k - 2) := by
        rw [← pow_add, show (k - 1) + (k - 1) = 2 * k - 2 by omega]
      have hexp2 : 10 ^ (k - 1) * 10 ^ (k - 1 - t) = 10 ^ (2 * k - 2 - t) := by
        rw [← pow_add, show (k - 1) + (k - 1 - t) = 2 * k - 2 - t by omega]
      calc 9 * 10 ^ (2 * k - 2) + 12 * 10 ^ (2 * k - 2 - t)
          ≤ (3 * 10 ^ (k - 1) + 2 * 10 ^ (k - 1 - t)) * (3 * 10 ^ (k - 1) + 2 * 10 ^ (k - 1 - t)) := by
            have : (3 * 10 ^ (k - 1) + 2 * 10 ^ (k - 1 - t)) * (3 * 10 ^ (k - 1) + 2 * 10 ^ (k - 1 - t)) =
                9 * (10 ^ (k - 1) * 10 ^ (k - 1)) + 12 * (10 ^ (k - 1) * 10 ^ (k - 1 - t)) +
                4 * (10 ^ (k - 1 - t) * 10 ^ (k - 1 - t)) := by ring
            rw [this, hexp1, hexp2]
            omega
        _ ≤ a * a := hmul
    have hpow_ten : 10 ^ (2 * k - 1 - t) = 10 * 10 ^ (2 * k - 2 - t) := by
      rw [show 2 * k - 1 - t = (2 * k - 2 - t) + 1 by omega, pow_succ']
    have hpow_pos : 0 < 10 ^ (2 * k - 2 - t) := by positivity
    omega
  · -- All middle digits are 0, so a = 3 + 3 * 10^(k-1), divisible by 3!
    have hmid : ∀ i, 1 ≤ i → (hi : i < (Nat.digits 10 a).length - 1) → (Nat.digits 10 a)[i]'(by omega) = 0 := by
      intro i hi1 hil
      by_contra hne
      apply hS
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      simpa [show i < (Nat.digits 10 a).length by omega] using hne
    have ha_eq := eq_two_digits_of_middle_zero a (by omega) hmid
    rw [hd0, hd_last, hd3] at ha_eq
    have h3dvd : 3 ∣ a := ⟨1 + 10 ^ (k - 1), by rw [ha_eq]; ring⟩
    rcases ha.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3e <;> omega

end Mse3198101H1

theorem OMA.solution : OMA.R_mse_3198101_R2_H2_R1.H1 := by
  refine ((Finset.range 10 ×ˢ Finset.range 10 : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨a, b⟩ ⟨hab, ha, _, hpal, _, hno1, _, hpal2, hodd, _, hodd2⟩
  dsimp only at hab ha hpal hno1 hpal2 hodd hodd2
  subst hab
  have hlt := Mse3198101H1.diag_lt_ten a ha hpal hno1 hpal2 hodd hodd2
  simp [hlt]
