import OMAReductions.R_oeis_a332786_R1_H1_R2_H2_R2
import Mathlib

/-
Elementary proof of the Wolstenholme-type mod p^4 harmonic congruence for A332786:
via the binomial identity sum_{k=1}^n (2^k - 1)/k = sum_{k=1}^n C(n, k)/k and
two-way pairings (m, p - m) and (2m, p - 2m) directly inside ZMod (p^3).
-/

namespace OMA.A332786Congruence

open Finset

private lemma harmonic_eq (h : ℕ → ℤ) (h0 : h 0 = 0)
    (hh : ∀ n : ℕ, h (n + 1) = (n + 1 : ℤ) * h n + n.factorial) (n : ℕ) :
    (h n : ℚ) = (n.factorial : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hh, hs, Finset.sum_insert hm, Nat.factorial_succ]
    push_cast
    rw [ih]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_two_pow_sub_one_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 1) / k =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) / k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hs, Finset.sum_insert hm, ih]
    have hdiff : ∑ k ∈ insert (n + 1) (Finset.Icc 1 n), ((n + 1).choose k : ℚ) / k -
        ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) / k =
        ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose (k - 1) : ℚ) / k := by
      rw [Finset.sum_insert hm, Nat.choose_self]
      have hterm : ∑ k ∈ Finset.Icc 1 n, (((n + 1).choose k : ℚ) / k - (n.choose k : ℚ) / k) =
          ∑ k ∈ Finset.Icc 1 n, (n.choose (k - 1) : ℚ) / k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpas : (n + 1).choose k = n.choose (k - 1) + n.choose k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp [Nat.choose_succ_succ]
        rw [hpas]
        push_cast
        ring
      rw [hs, Finset.sum_insert hm, Nat.add_sub_cancel, Nat.choose_self, ← hterm]
      rw [Finset.sum_sub_distrib]
      push_cast
      ring
    have hstep : ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose (k - 1) : ℚ) / k =
        ((2 : ℚ) ^ (n + 1) - 1) / (n + 1) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          (n.choose (k - 1) : ℚ) / k = ((n + 1).choose k : ℚ) / (n + 1) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hid : (n + 1) * n.choose j = (j + 1) * (n + 1).choose (j + 1) := by
          simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n j
        have hidQ : ((n : ℚ) + 1) * (n.choose j : ℚ) =
            ((j : ℚ) + 1) * ((n + 1).choose (j + 1) : ℚ) := by exact_mod_cast hid
        have hjpos : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hnpos : ((n : ℚ) + 1) ≠ 0 := by positivity
        change (n.choose j : ℚ) / (((j + 1 : ℕ) : ℚ)) = ((n + 1).choose (j + 1) : ℚ) / ((n : ℚ) + 1)
        push_cast
        rw [div_eq_div_iff hjpos hnpos]
        linarith
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      have hsum_all : ∑ k ∈ Finset.range (n + 2), (n + 1).choose k = 2 ^ (n + 1) :=
        Nat.sum_range_choose (n + 1)
      have hsplit : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right] at hsum_all
      have hsumQ : (1 : ℚ) + ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℚ) =
          (2 : ℚ) ^ (n + 1) := by exact_mod_cast hsum_all
      linarith
    push_cast
    linarith

private lemma coprime_zmod_inv_mul {p a : ℕ} (hcop : a.Coprime (p ^ 3)) :
    (a : ZMod (p ^ 3)) * (a : ZMod (p ^ 3))⁻¹ = 1 := by
  have hu : IsUnit (a : ZMod (p ^ 3)) := (ZMod.isUnit_iff_coprime a (p ^ 3)).mpr hcop
  exact ZMod.mul_inv_of_unit _ hu

private lemma unit_of_lt_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 :=
  coprime_zmod_inv_mul ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm.pow_right 3)

private lemma zmod_p3_zero (p : ℕ) : ((p : ZMod (p ^ 3))) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma inv_sub_p_mod_p3 {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ =
      -((k : ZMod (p ^ 3))⁻¹) - (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹) ^ 2 -
        (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  have h1 : ((p - k : ℕ) : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
    unit_of_lt_prime hp (by omega) (by omega)
  have hk : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := unit_of_lt_prime hp hk1 hkp
  have hcast : ((p - k : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) - (k : ZMod (p ^ 3)) := by
    rw [Nat.cast_sub (by omega)]
  have hp3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := zmod_p3_zero p
  set x : ZMod (p ^ 3) := (k : ZMod (p ^ 3))⁻¹
  set rhs : ZMod (p ^ 3) := -x - (p : ZMod (p ^ 3)) * x ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * x ^ 3
  have hprod : ((p - k : ℕ) : ZMod (p ^ 3)) * rhs = 1 := by
    rw [hcast]
    dsimp only [rhs]
    calc
      ((p : ZMod (p ^ 3)) - (k : ZMod (p ^ 3))) *
          (-x - (p : ZMod (p ^ 3)) * x ^ 2 - (p : ZMod (p ^ 3)) ^ 2 * x ^ 3)
        = ((k : ZMod (p ^ 3)) * x) * (1 + (p : ZMod (p ^ 3)) * x + (p : ZMod (p ^ 3)) ^ 2 * x ^ 2) -
          (p : ZMod (p ^ 3)) * x - (p : ZMod (p ^ 3)) ^ 2 * x ^ 2 -
          ((p : ZMod (p ^ 3))) ^ 3 * x ^ 3 := by ring
      _ = 1 := by rw [hk, hp3]; ring
  calc
    ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ = 1 * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := (one_mul _).symm
    _ = (((p - k : ℕ) : ZMod (p ^ 3)) * rhs) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hprod]
    _ = rhs * (((p - k : ℕ) : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) := by ring
    _ = rhs := by rw [h1, mul_one]

private lemma choose_pred_mod_p {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ∃ z : ZMod (p ^ 3), (((p - 1).choose (k - 1) : ℕ) : ZMod (p ^ 3)) =
      (-1 : ZMod (p ^ 3)) ^ (k - 1) + (p : ZMod (p ^ 3)) * z := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ j =>
      obtain ⟨z, hz⟩ := ih (by omega) (by omega)
      have hpas : (p - 1).choose (j + 1) + (p - 1).choose j = p.choose (j + 1) := by
        have hp1 : p - 1 + 1 = p := by omega
        have h := Nat.choose_succ_succ (p - 1) j
        change (p - 1 + 1).choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) at h
        rw [hp1] at h
        omega
      have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ZMod (p ^ 3)) - z, ?_⟩
      have hcast : (((p - 1).choose (j + 1) : ℕ) : ZMod (p ^ 3)) +
          (((p - 1).choose j : ℕ) : ZMod (p ^ 3)) = (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) := by
        simpa [Nat.cast_add, Nat.cast_mul] using
          congrArg (fun t : ℕ => (t : ZMod (p ^ 3))) (hpas.trans hq)
      simp only [Nat.add_sub_cancel] at hz ⊢
      have hpow : (-1 : ZMod (p ^ 3)) ^ (j + 1) = -((-1 : ZMod (p ^ 3)) ^ j) := by
        rw [pow_succ']; ring
      linear_combination hcast - hz - hpow

private lemma p_mul_inv_sub_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 3)) * (((p - k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
      (p : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹) ^ 2 +
        2 * (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  rw [inv_sub_p_mod_p3 hp hk1 hkp]
  have hp3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := zmod_p3_zero p
  set P : ZMod (p ^ 3) := (p : ZMod (p ^ 3))
  set x : ZMod (p ^ 3) := (k : ZMod (p ^ 3))⁻¹
  calc
    P * (-x - P * x ^ 2 - P ^ 2 * x ^ 3) ^ 2
      = P * x ^ 2 + 2 * P ^ 2 * x ^ 3 +
          P ^ 3 * (3 * x ^ 4 + 2 * P * x ^ 5 + P ^ 2 * x ^ 6) := by ring
    _ = P * x ^ 2 + 2 * P ^ 2 * x ^ 3 := by rw [hp3]; ring

private lemma p2_mul_inv_sub_cube {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 3)) ^ 2 * (((p - k : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 =
      -((p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3) := by
  rw [inv_sub_p_mod_p3 hp hk1 hkp]
  have hp3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := zmod_p3_zero p
  set P : ZMod (p ^ 3) := (p : ZMod (p ^ 3))
  set x : ZMod (p ^ 3) := (k : ZMod (p ^ 3))⁻¹
  calc
    P ^ 2 * (-x - P * x ^ 2 - P ^ 2 * x ^ 3) ^ 3
      = -(P ^ 2 * x ^ 3) - P ^ 3 * (3 * x ^ 4 + 6 * P * x ^ 5 + 7 * P ^ 2 * x ^ 6 +
          6 * P ^ 3 * x ^ 7 + 3 * P ^ 4 * x ^ 8 + P ^ 5 * x ^ 9) := by ring
    _ = -(P ^ 2 * x ^ 3) := by rw [hp3]; ring

private lemma sum_Icc_rev {α : Type*} [AddCommMonoid α] (p : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (p - 1), f (p - k) = ∑ k ∈ Finset.Icc 1 (p - 1), f k := by
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  · intro k hk
    refine ⟨p - k, ?_, ?_⟩
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk; omega
  · intro _ _; rfl

private lemma sum_Icc_half_pair {α : Type*} [AddCommMonoid α] {p : ℕ} (hodd : Odd p) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (p - 1), f k =
      ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (f m + f (p - m)) := by
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by rcases hodd with ⟨t, rfl⟩; omega
  rw [Finset.sum_add_distrib]
  have hpart : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
  · intro m hm
    refine ⟨p - m, ?_, ?_⟩
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hm; omega
  · intro k hk
    have : p - (p - k) = k := by simp only [Finset.mem_Icc] at hk; omega
    rw [this]

private lemma sum_Icc_even_odd_pair {α : Type*} [AddCommMonoid α] {p : ℕ} (hodd : Odd p)
    (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 (p - 1), f k =
      ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), (f (2 * m) + f (p - 2 * m)) := by
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by rcases hodd with ⟨t, rfl⟩; omega
  rw [Finset.sum_add_distrib]
  let E := (Finset.Icc 1 (p - 1)).filter Even
  let O := (Finset.Icc 1 (p - 1)).filter (fun k => ¬ Even k)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p - 1)) Even f).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases hk.2 with ⟨t, rfl⟩; omega
    · intro k1 hk1 k2 hk2 hdiv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      rcases hk1.2 with ⟨t1, rfl⟩; rcases hk2.2 with ⟨t2, rfl⟩; omega
    · intro m hm
      refine ⟨2 * m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨by omega, ⟨m, by ring⟩⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨t, rfl⟩
      congr 1; omega
  · refine Finset.sum_bij (fun k _ => (p - k) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hko : k % 2 = 1 := by
        rw [Nat.even_iff] at hk; omega
      omega
    · intro k1 hk1 k2 hk2 hdiv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      have h1 : k1 % 2 = 1 := by rw [Nat.even_iff] at hk1; omega
      have h2 : k2 % 2 = 1 := by rw [Nat.even_iff] at hk2; omega
      omega
    · intro m hm
      refine ⟨p - 2 * m, ?_, by simp only [Finset.mem_Icc] at hm; omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.even_iff]; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hko : k % 2 = 1 := by rw [Nat.even_iff] at hk; omega
      congr 1; omega

private lemma main_zmod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 * ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ =
      3 * ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h2u : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 :=
    unit_of_lt_prime hp (k := 2) (by omega) (by omega)
  have hp3 : ((p : ZMod (p ^ 3))) ^ 3 = 0 := zmod_p3_zero p
  set P : ZMod (p ^ 3) := (p : ZMod (p ^ 3))
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by rcases hodd with ⟨t, rfl⟩; omega
  set H1 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹
  set H2 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 3))⁻¹) ^ 2
  set H3 : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 3))⁻¹) ^ 3
  set H2h : ZMod (p ^ 3) := ∑ m ∈ Finset.Icc 1 h, ((m : ZMod (p ^ 3))⁻¹) ^ 2
  set H3h : ZMod (p ^ 3) := ∑ m ∈ Finset.Icc 1 h, ((m : ZMod (p ^ 3))⁻¹) ^ 3
  set S : ZMod (p ^ 3) := ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹
  -- Fact 1: 2 * P^2 * H3 = 0
  have hH3_zero : 2 * P ^ 2 * H3 = 0 := by
    have hrev : P ^ 2 * H3 = -(P ^ 2 * H3) := by
      dsimp only [H3]
      rw [Finset.mul_sum]
      nth_rw 1 [← sum_Icc_rev p (fun k => P ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
      exact p2_mul_inv_sub_cube hp hk1 (by omega)
    linear_combination hrev
  -- Fact 2: 2 * H1 = -P * H2
  have hH1_H2 : 2 * H1 = -(P * H2) := by
    have hsum : H1 = -H1 - P * H2 - P ^ 2 * H3 := by
      dsimp only [H1, H2, H3]
      nth_rw 1 [← sum_Icc_rev p (fun k => (k : ZMod (p ^ 3))⁻¹)]
      have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
          ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ =
            -((k : ZMod (p ^ 3))⁻¹) - P * ((k : ZMod (p ^ 3))⁻¹) ^ 2 -
              P ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3 := fun k hk => by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
        exact inv_sub_p_mod_p3 hp hk1 (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 : 4 * H1 = -(2 * P * H2) := by linear_combination 2 * hsum - hH3_zero
    calc
      2 * H1 = (2 : ZMod (p ^ 3))⁻¹ * (4 * H1) := by
        have : (2 : ZMod (p ^ 3))⁻¹ * 4 = 2 := by
          calc
            (2 : ZMod (p ^ 3))⁻¹ * 4 = (2 * (2 : ZMod (p ^ 3))⁻¹) * 2 := by ring
            _ = 2 := by rw [h2u, one_mul]
        linear_combination H1 * this.symm
      _ = (2 : ZMod (p ^ 3))⁻¹ * (-(2 * P * H2)) := by rw [h4]
      _ = -(P * H2) := by
        have : (2 : ZMod (p ^ 3))⁻¹ * 2 = 1 := by rw [mul_comm]; exact h2u
        linear_combination -(P * H2) * this
  -- Fact 3: Pairing 1 gives P * H2 = 2 * P * H2h + 2 * P^2 * H3h
  have hpair1 : P * H2 = 2 * P * H2h + 2 * P ^ 2 * H3h := by
    dsimp only [H2, H2h, H3h]
    rw [Finset.mul_sum, sum_Icc_half_pair hodd]
    have hterm : ∀ m ∈ Finset.Icc 1 h,
        P * ((m : ZMod (p ^ 3))⁻¹) ^ 2 + P * (((p - m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
          2 * P * ((m : ZMod (p ^ 3))⁻¹) ^ 2 + 2 * P ^ 2 * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmh⟩
      rw [p_mul_inv_sub_sq hp hm1 (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Fact 4: Pairing 2 gives 4 * P * H2 = 2 * P * H2h + P^2 * H3h
  have hpair2 : 4 * P * H2 = 2 * P * H2h + P ^ 2 * H3h := by
    dsimp only [H2, H2h, H3h]
    rw [Finset.mul_sum, sum_Icc_even_odd_pair hodd]
    have hterm : ∀ m ∈ Finset.Icc 1 h,
        4 * P * (((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 +
          4 * P * (((p - 2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
          2 * P * ((m : ZMod (p ^ 3))⁻¹) ^ 2 + P ^ 2 * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmh⟩
      have h2m_lt : 2 * m < p := by omega
      have h2m_inv : ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = (2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹ := by
        have h1 : ((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
          unit_of_lt_prime hp (by omega) h2m_lt
        have hmu : (m : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))⁻¹ = 1 :=
          unit_of_lt_prime hp hm1 (by omega)
        have hprod : ((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) = 1 := by
          push_cast
          calc
            (2 : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹)
              = (2 * (2 : ZMod (p ^ 3))⁻¹) * ((m : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))⁻¹) := by ring
            _ = 1 := by rw [h2u, hmu, mul_one]
        calc
          ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = 1 * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ := (one_mul _).symm
          _ = (((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹)) *
                ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hprod]
          _ = ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) *
                (((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) := by ring
          _ = (2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹ := by rw [h1, mul_one]
      have hsq := p_mul_inv_sub_sq hp (k := 2 * m) (by omega) h2m_lt
      have h4sq : 4 * P * (((p - 2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 =
          4 * P * (((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 2 +
            8 * P ^ 2 * (((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 := by
        linear_combination 4 * hsq
      rw [h4sq, h2m_inv]
      have h2_sq : 4 * ((2 : ZMod (p ^ 3))⁻¹) ^ 2 = 1 := by
        calc
          4 * ((2 : ZMod (p ^ 3))⁻¹) ^ 2 = (2 * (2 : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h2u, one_pow]
      have h2_cu : 8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3 = 1 := by
        calc
          8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3 = (2 * (2 : ZMod (p ^ 3))⁻¹) ^ 3 := by ring
          _ = 1 := by rw [h2u, one_pow]
      calc
        4 * P * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) ^ 2 +
            (4 * P * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) ^ 2 +
              8 * P ^ 2 * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) ^ 3)
          = 2 * P * (4 * ((2 : ZMod (p ^ 3))⁻¹) ^ 2) * ((m : ZMod (p ^ 3))⁻¹) ^ 2 +
              P ^ 2 * (8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3) * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by ring
        _ = 2 * P * ((m : ZMod (p ^ 3))⁻¹) ^ 2 + P ^ 2 * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by
          rw [h2_sq, h2_cu]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Eliminate H2h: 3 * P * H2 = -P^2 * H3h
  have hH2_H3h : 3 * P * H2 = -(P ^ 2 * H3h) := by linear_combination hpair2 - hpair1
  -- Fact 5: 8 * S = P^2 * H3h
  have hS_H3h : 8 * S = P ^ 2 * H3h := by
    have h2S : 2 * S = ∑ k ∈ Finset.Icc 1 (p - 1),
        (-(P ^ 2) * (-1 : ZMod (p ^ 3)) ^ (k - 1) * ((k : ZMod (p ^ 3))⁻¹) ^ 3) := by
      have hsym : S = ∑ k ∈ Finset.Icc 1 (p - 1),
          (p.choose k : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by
        dsimp only [S]
        rw [← sum_Icc_rev p (fun k => (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹)]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
        rw [Nat.choose_symm (by omega : k ≤ p)]
      have hadd : 2 * S = ∑ k ∈ Finset.Icc 1 (p - 1),
          (p.choose k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) := by
        calc
          2 * S = S + S := by ring
          _ = ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ +
              ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by
            nth_rw 2 [hsym]
          _ = ∑ k ∈ Finset.Icc 1 (p - 1),
              (p.choose k : ZMod (p ^ 3)) * ((k : ZMod (p ^ 3))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hadd]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
      have hku : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 := unit_of_lt_prime hp hk1 (by omega)
      have hpk_u : ((p - k : ℕ) : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
        unit_of_lt_prime hp (by omega) (by omega)
      have hsum_inv : (k : ZMod (p ^ 3))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ =
          P * (k : ZMod (p ^ 3))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by
        have hcast : ((p - k : ℕ) : ZMod (p ^ 3)) + (k : ZMod (p ^ 3)) = P := by
          rw [Nat.cast_sub (by omega)]; ring
        calc
          (k : ZMod (p ^ 3))⁻¹ + ((p - k : ℕ) : ZMod (p ^ 3))⁻¹
            = (k : ZMod (p ^ 3))⁻¹ * (((p - k : ℕ) : ZMod (p ^ 3)) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) +
              ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by
              rw [hpk_u, hku, mul_one, one_mul]
          _ = (((p - k : ℕ) : ZMod (p ^ 3)) + (k : ZMod (p ^ 3))) *
                (k : ZMod (p ^ 3))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by ring
          _ = P * (k : ZMod (p ^ 3))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hcast]
      have hch_eq : (p.choose k : ZMod (p ^ 3)) =
          P * ((p - 1).choose (k - 1) : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hp1 : p = (p - 1) + 1 := by omega
        have hid : (j + 1) * p.choose (j + 1) = p * (p - 1).choose j := by
          have := Nat.add_one_mul_choose_eq (p - 1) j
          rw [← hp1] at this
          simpa [Nat.mul_comm] using this.symm
        have hidZ : (((j + 1 : ℕ) : ZMod (p ^ 3))) * (p.choose (j + 1) : ZMod (p ^ 3)) =
            P * (((p - 1).choose j : ℕ) : ZMod (p ^ 3)) := by
          simpa [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod (p ^ 3))) hid
        change (p.choose (j + 1) : ZMod (p ^ 3)) =
            P * (((p - 1).choose j : ℕ) : ZMod (p ^ 3)) * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹
        have hju : (((j + 1 : ℕ) : ZMod (p ^ 3))) * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ = 1 := hku
        calc
          (p.choose (j + 1) : ZMod (p ^ 3))
            = ((((j + 1 : ℕ) : ZMod (p ^ 3))) * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹) *
                (p.choose (j + 1) : ZMod (p ^ 3)) := by rw [hju, one_mul]
          _ = ((((j + 1 : ℕ) : ZMod (p ^ 3))) * (p.choose (j + 1) : ZMod (p ^ 3))) *
                (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := by ring
          _ = P * (((p - 1).choose j : ℕ) : ZMod (p ^ 3)) * (((j + 1 : ℕ) : ZMod (p ^ 3)))⁻¹ := by
            rw [hidZ]
      obtain ⟨z, hz⟩ := choose_pred_mod_p hp hk1 (by omega)
      rw [hsum_inv, hch_eq, hz, inv_sub_p_mod_p3 hp hk1 (by omega)]
      set x : ZMod (p ^ 3) := (k : ZMod (p ^ 3))⁻¹
      set sgn : ZMod (p ^ 3) := (-1 : ZMod (p ^ 3)) ^ (k - 1)
      calc
        P * (sgn + P * z) * x * (P * x * (-x - P * x ^ 2 - P ^ 2 * x ^ 3))
          = -(P ^ 2) * sgn * x ^ 3 - P ^ 3 * (sgn * x ^ 4 + P * sgn * x ^ 5 +
              z * x ^ 3 + P * z * x ^ 4 + P ^ 2 * z * x ^ 5) := by ring
        _ = -(P ^ 2) * sgn * x ^ 3 := by rw [hp3]; ring
    -- Split sum_{k=1}^{p-1} (-1)^(k-1)/k^3 into even (2m, sign -1) and odd (p - 2m, sign +1)
    have hsplit_alt : 2 * S =
        ∑ m ∈ Finset.Icc 1 h,
          (P ^ 2 * (((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3 -
            P ^ 2 * (((p - 2 * m : ℕ) : ZMod (p ^ 3))⁻¹) ^ 3) := by
      rw [h2S, sum_Icc_even_odd_pair hodd]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmh⟩
      have hsign_even : (-1 : ZMod (p ^ 3)) ^ (2 * m - 1) = -1 := by
        have hodd_e : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
        exact hodd_e.neg_one_pow
      have hsign_odd : (-1 : ZMod (p ^ 3)) ^ (p - 2 * m - 1) = 1 := by
        have heven_o : Even (p - 2 * m - 1) := ⟨h - m, by omega⟩
        exact heven_o.neg_one_pow
      rw [hsign_even, hsign_odd]
      ring
    have h4mul : 8 * S = 4 * (2 * S) := by ring
    rw [h4mul, hsplit_alt, Finset.mul_sum]
    dsimp only [H3h]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmh⟩
    have h2m_lt : 2 * m < p := by omega
    rw [p2_mul_inv_sub_cube hp (k := 2 * m) (by omega) h2m_lt]
    have h2m_inv : ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = (2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹ := by
      have h1 : ((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = 1 :=
        unit_of_lt_prime hp (by omega) h2m_lt
      have hmu : (m : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))⁻¹ = 1 :=
        unit_of_lt_prime hp hm1 (by omega)
      have hprod : ((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) = 1 := by
        push_cast
        calc
          (2 : ZMod (p ^ 3)) * (m : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹)
            = (2 * (2 : ZMod (p ^ 3))⁻¹) * ((m : ZMod (p ^ 3)) * (m : ZMod (p ^ 3))⁻¹) := by ring
          _ = 1 := by rw [h2u, hmu, mul_one]
      calc
        ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ = 1 * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ := (one_mul _).symm
        _ = (((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹)) *
              ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹ := by rw [hprod]
        _ = ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) *
              (((2 * m : ℕ) : ZMod (p ^ 3)) * ((2 * m : ℕ) : ZMod (p ^ 3))⁻¹) := by ring
        _ = (2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹ := by rw [h1, mul_one]
    rw [h2m_inv]
    have h2_cu : 8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3 = 1 := by
      calc
        8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3 = (2 * (2 : ZMod (p ^ 3))⁻¹) ^ 3 := by ring
        _ = 1 := by rw [h2u, one_pow]
    calc
      4 * (P ^ 2 * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) ^ 3 -
          -(P ^ 2 * ((2 : ZMod (p ^ 3))⁻¹ * (m : ZMod (p ^ 3))⁻¹) ^ 3))
        = P ^ 2 * (8 * ((2 : ZMod (p ^ 3))⁻¹) ^ 3) * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by ring
      _ = P ^ 2 * ((m : ZMod (p ^ 3))⁻¹) ^ 3 := by rw [h2_cu, mul_one]
  -- Combine: 8 * S = P^2 * H3h = -3 * P * H2 = 6 * H1, then divide by 2!
  have h86 : 8 * S = 6 * H1 := by linear_combination hS_H3h + hH2_H3h - 3 * hH1_H2
  calc
    4 * S = (2 : ZMod (p ^ 3))⁻¹ * (8 * S) := by
      have : (2 : ZMod (p ^ 3))⁻¹ * 8 = 4 := by
        calc
          (2 : ZMod (p ^ 3))⁻¹ * 8 = (2 * (2 : ZMod (p ^ 3))⁻¹) * 4 := by ring
          _ = 4 := by rw [h2u, one_mul]
      linear_combination S * this.symm
    _ = (2 : ZMod (p ^ 3))⁻¹ * (6 * H1) := by rw [h86]
    _ = 3 * H1 := by
      have : (2 : ZMod (p ^ 3))⁻¹ * 6 = 3 := by
        calc
          (2 : ZMod (p ^ 3))⁻¹ * 6 = (2 * (2 : ZMod (p ^ 3))⁻¹) * 3 := by ring
          _ = 3 := by rw [h2u, one_mul]
      linear_combination H1 * this

end OMA.A332786Congruence

open Finset

theorem OMA.solution : OMA.R_oeis_a332786_R1_H1_R2_H2_R2.H1 := by
  intro b h hb0 hb hh0 hh p hp hp5
  have hbp : (b p : ℚ) = (p.factorial : ℚ) * ∑ k ∈ Finset.Icc 1 p, (2 : ℚ) ^ (k - 1) / k :=
    OMA.R_oeis_a332786_R1_H1_R2_H2_R2.weighted b hb0 hb p
  have hhp : (h (p - 1) : ℚ) = ((p - 1).factorial : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k :=
    OMA.A332786Congruence.harmonic_eq h hh0 hh (p - 1)
  have hcomb := OMA.A332786Congruence.sum_two_pow_sub_one_div p
  have hs : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmp : p ∉ Finset.Icc 1 (p - 1) := by simp; omega
  have hfac : (p.factorial : ℚ) = (p : ℚ) * ((p - 1).factorial : ℚ) := by
    have he := Nat.factorial_succ (p - 1)
    rw [Nat.sub_add_cancel hp.pos] at he
    exact_mod_cast he
  have h2pow : ∑ k ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ k / k =
      2 * ∑ k ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ (k - 1) / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [this]; ring
  have hcomb_split : ((2 : ℚ) ^ p - 2) / p + 2 * ∑ k ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ (k - 1) / k -
      ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k =
      ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) / k := by
    rw [hs, Finset.sum_insert hmp, Finset.sum_insert hmp, Nat.choose_self] at hcomb
    have hsplit_sub : ∑ k ∈ Finset.Icc 1 (p - 1), ((2 : ℚ) ^ k - 1) / k =
        ∑ k ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ k / k - ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit_sub, h2pow] at hcomb
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast at hcomb
    linarith [show ((2 : ℚ) ^ p - 1) / p - 1 / p = ((2 : ℚ) ^ p - 2) / p by ring]
  -- Define integer M := sum_{k=1}^{p-1} (4 * C(p,k) - 3) * ((p-1)! / k)
  let M : ℤ := ∑ k ∈ Finset.Icc 1 (p - 1),
    (4 * (p.choose k : ℤ) - 3) * (((p - 1).factorial / k : ℕ) : ℤ)
  have hM_eq : (8 * (b p - (p - 1).factorial) - 7 * p * h (p - 1) : ℚ) = (p : ℚ) * (M : ℚ) := by
    have hMQ : (M : ℚ) = ((p - 1).factorial : ℚ) *
        (4 * ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) / k -
          3 * ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k) := by
      dsimp only [M]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
      rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
      have hdvd : k ∣ (p - 1).factorial := Nat.dvd_factorial hk1 hkp
      have hdivQ : (((p - 1).factorial / k : ℕ) : ℚ) = ((p - 1).factorial : ℚ) / (k : ℚ) := by
        rw [Nat.cast_div hdvd (by exact_mod_cast (by omega : k ≠ 0))]
      rw [hdivQ]; ring
    rw [hMQ, hbp, hs, Finset.sum_insert hmp, hfac, hhp]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h2p : (2 : ℚ) ^ p = 2 * (2 : ℚ) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hmul_comb : ((2 : ℚ) ^ p - 2) +
        2 * (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (2 : ℚ) ^ (k - 1) / k -
        (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / k =
        (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ℚ) / k := by
      have := congrArg (fun t => (p : ℚ) * t) hcomb_split
      field_simp [hpQ] at this ⊢
      linarith
    have hterm_p : (p : ℚ) * ((p - 1).factorial : ℚ) * ((2 : ℚ) ^ (p - 1) / p) =
        ((p - 1).factorial : ℚ) * (2 : ℚ) ^ (p - 1) := by
      field_simp [hpQ]
    linear_combination 4 * ((p - 1).factorial : ℚ) * hmul_comb + 8 * hterm_p -
      4 * ((p - 1).factorial : ℚ) * h2p
  have hInt : 8 * (b p - (p - 1).factorial) - 7 * (p : ℤ) * h (p - 1) = (p : ℤ) * M := by
    exact_mod_cast hM_eq
  rw [hInt, show (p : ℤ) ^ 4 = (p : ℤ) * (p : ℤ) ^ 3 by ring]
  apply mul_dvd_mul_left (p : ℤ)
  -- Show (p : ℤ)^3 ∣ M by showing (M : ZMod (p^3)) = 0
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast_M : (M : ZMod (p ^ 3)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) *
        (4 * ∑ k ∈ Finset.Icc 1 (p - 1), (p.choose k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ -
          3 * ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 3))⁻¹) := by
    dsimp only [M]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkp⟩
    have hdvd : k ∣ (p - 1).factorial := Nat.dvd_factorial hk1 hkp
    have hku : (k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ = 1 :=
      OMA.A332786Congruence.unit_of_lt_prime hp hk1 (by omega)
    have hdivZ : (((p - 1).factorial / k : ℕ) : ZMod (p ^ 3)) =
        (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ := by
      have hmul : k * ((p - 1).factorial / k) = (p - 1).factorial := Nat.mul_div_cancel' hdvd
      have hmulZ : (k : ZMod (p ^ 3)) * (((p - 1).factorial / k : ℕ) : ZMod (p ^ 3)) =
          (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) := by
        simpa [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod (p ^ 3))) hmul
      calc
        (((p - 1).factorial / k : ℕ) : ZMod (p ^ 3))
          = ((k : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) *
              (((p - 1).factorial / k : ℕ) : ZMod (p ^ 3)) := by rw [hku, one_mul]
        _ = ((k : ZMod (p ^ 3)) * (((p - 1).factorial / k : ℕ) : ZMod (p ^ 3))) *
              (k : ZMod (p ^ 3))⁻¹ := by ring
        _ = (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹ := by rw [hmulZ]
    rw [hdivZ]; ring
  rw [hcast_M, OMA.A332786Congruence.main_zmod_p3 hp hp5, sub_self, mul_zero]
