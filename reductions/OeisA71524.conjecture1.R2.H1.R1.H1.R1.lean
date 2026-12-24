import OMAReductions.R_OeisA71524_conjecture1_R2_H1_R1

-- Reduction OeisA71524.conjecture1.R2.H1.R1.H1.R1 of step OeisA71524.conjecture1.R2.H1.R1.H1
-- Credit: @Schnuffel356

namespace OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1

open Finset Matrix
open scoped Matrix

/- Two evaluations of the row character polynomial. The signs in a
column multiply to -1 exactly for odd coverage by the chosen rows.
The first estimate allows for the empty word, the second tests the
opposite end of the weight distribution. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n →
  let M : Fin n → Fin n → ℕ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  (∑ t ∈ (univ : Finset (Fin n)).powerset,
    ∏ j, ((∏ i ∈ t, (-1 : ℤ) ^ M i j) + 4)) <
    2^n * (4^n + 4^(n - n/5 + 1))

def H2 : Prop := ∀ n : ℕ, 15 ≤ n →
  let M : Fin n → Fin n → ℕ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  (∑ t ∈ (univ : Finset (Fin n)).powerset,
    ∏ j, (4 * (∏ i ∈ t, (-1 : ℤ) ^ M i j) + 1)) <
    2^n * 4^(n - n/5 + 1)

variable {n : ℕ}

/- Expand by columns, transpose the rectangle of signs and
resum by rows. This works for arbitrary integer weights. -/
theorem transform (M : Fin n → Fin n → ℕ) (a b : ℤ) :
    (∑ t ∈ (univ : Finset (Fin n)).powerset,
      ∏ j, (a * (∏ i ∈ t, (-1 : ℤ) ^ M i j) + b)) =
    ∑ s ∈ (univ : Finset (Fin n)).powerset,
      a^s.card * b^(n - s.card) *
        ∏ i, ((-1 : ℤ) ^ (∑ j ∈ s, M i j) + 1) := by
  simp only [Finset.prod_add, prod_mul_distrib, prod_const, one_pow, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin,
    prod_comm (s := s) (t := t)]
  simp only [Finset.prod_pow_eq_pow_sum]
  ring

theorem mass (M : Fin n → Fin n → ℕ) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : Finset (Fin n)) (hs : s.Nonempty)
    (he : ∀ i, Even (∑ j ∈ s, M i j)) :
    2^n * (b^n + a^s.card * b^(n - s.card)) ≤
      ∑ t ∈ (univ : Finset (Fin n)).powerset,
        ∏ j, (a * (∏ i ∈ t, (-1 : ℤ) ^ M i j) + b) := by
  rw [transform]
  let f := fun u : Finset (Fin n) => a^u.card * b^(n - u.card) *
    ∏ i, ((-1 : ℤ) ^ (∑ j ∈ u, M i j) + 1)
  have nn (u : Finset (Fin n)) : 0 ≤ f u := by
    refine mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_)
    rw [neg_one_pow_eq_ite]
    split <;> norm_num
  have sub : ({∅, s} : Finset (Finset (Fin n))) ⊆ univ.powerset := by
    intro u _
    exact mem_powerset.mpr (subset_univ u)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun u _ _ => nn u))
  rw [sum_pair hs.ne_empty.symm]
  have e (i) : (-1 : ℤ) ^ (∑ j ∈ s, M i j) = 1 := (he i).neg_one_pow
  simp [f, e]
  linarith

theorem parity (M : Fin n → Fin n → ℕ) (x : Fin n → ℤ)
    (h : ∀ i, 2 ∣ ∑ j, (M i j : ℤ) * x j) (i : Fin n) :
    Even (∑ j ∈ univ.filter (fun j => x j % 2 ≠ 0), M i j) := by
  rw [even_iff_two_dvd]
  have hd : (2 : ℤ) ∣ (∑ j, (M i j : ℤ) * x j) -
      ∑ j, if x j % 2 ≠ 0 then (M i j : ℤ) else 0 := by
    rw [← sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    split
    · rw [← mul_sub_one]
      exact dvd_mul_of_dvd_right (by omega) _
    · rw [sub_zero]
      exact dvd_mul_of_dvd_right (by omega) _
  have hh : (2 : ℤ) ∣ ∑ j ∈ univ.filter (fun j => x j % 2 ≠ 0), (M i j : ℤ) := by
    rw [sum_filter]
    exact (dvd_sub_right (h i)).mp hd
  exact_mod_cast hh

theorem main : H1 → H2 → OMA.R_OeisA71524_conjecture1_R2_H1_R1.H1 := by
  intro low high n hn
  let M : Fin n → Fin n → ℕ := fun i j =>
    if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then 1 else 0
  intro A x hx nz b
  let s := univ.filter (fun j => x j % 2 ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := nz
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have he : ∀ i, Even (∑ j ∈ s, M i j) := by
    apply parity M x
    intro i
    simpa [Matrix.mulVec, dotProduct, A, M, apply_ite] using hx i
  have bound : s.card ≤ n := by simpa using card_le_univ s
  by_cases hb : b % 2 = 0
  · rw [hb]
    change n / 5 ≤ s.card
    by_contra! h
    have l := low n hn
    have m := mass M 1 4 (by decide) (by decide) s hs he
    simp only [one_mul, one_pow] at m
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 4)
        (show n - n/5 + 1 ≤ n - s.card by omega)) _) (by positivity)) m)) l
  · have eq : univ.filter (fun j => x j % 2 ≠ b % 2) = univ \ s := by
      ext j
      simp only [s, mem_filter, mem_sdiff, mem_univ, true_and]
      omega
    rw [eq, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
    change n / 5 ≤ n - s.card
    by_contra! h
    have m := mass M 4 1 (by decide) (by decide) s hs he
    simp only [one_pow, mul_one] at m
    have p := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 4)
      (show n - n/5 + 1 ≤ s.card by omega)
    exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left
      (show (4:ℤ)^(n - n/5 + 1) ≤ 1 + 4^s.card by omega) (by positivity)) m)) (high n hn)

end OMA.R_OeisA71524_conjecture1_R2_H1_R1_H1_R1
