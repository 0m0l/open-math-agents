import OMAReductions.R_oeis_a373613_R1_H2_R1_H2_R1

-- Step oeis-a373613.R1.H2.R1.H2.R1.H1
-- Credit: @francescog91

open Finset

/-- At a cutoff between two scaled divisors, use the gap bound at the
first divisor reaching the cutoff. Beyond the last, use the total sum. -/
private lemma scaled_gap (r c t : ℕ)
    (h : ∀ d ∈ r.divisors, d ≤ 1 + ∑ e ∈ r.divisors.filter (fun e => e < d), e)
    (ht : t ≤ c * (1 + ∑ e ∈ r.divisors, e)) :
    t ≤ c + ∑ e ∈ r.divisors.filter (fun e => c * e < t), c * e := by
  let U := r.divisors.filter (fun e => t ≤ c * e)
  by_cases hu : U.Nonempty
  · let x := U.min' hu
    obtain ⟨hx, htx⟩ := mem_filter.mp (U.min'_mem hu)
    have sub : r.divisors.filter (fun e => e < x) ⊆
        r.divisors.filter (fun e => c * e < t) := by
      intro e he
      obtain ⟨her, hex⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨her, lt_of_not_ge fun hte =>
        hex.not_ge (U.min'_le e (mem_filter.mpr ⟨her, hte⟩))⟩
    have H := htx.trans (Nat.mul_le_mul_left c (h x hx))
    rw [mul_add, mul_one, Finset.mul_sum] at H
    exact H.trans (Nat.add_le_add_left (sum_le_sum_of_subset sub) _)
  · have all : r.divisors.filter (fun e => c * e < t) = r.divisors :=
      filter_true_of_mem fun e he =>
        lt_of_not_ge fun hte => hu ⟨e, mem_filter.mpr ⟨he, hte⟩⟩
    rw [all, ← Finset.mul_sum]
    simpa only [mul_add, mul_one] using ht

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1_H2_R1.H1 := by
  intro r s h hs d hd
  have hrs := Nat.ne_zero_of_mem_divisors hd
  have hr : r ≠ 0 := left_ne_zero_of_mul hrs
  have sp : 0 < s := Nat.pos_of_ne_zero (right_ne_zero_of_mul hrs)
  let A := r.divisors.filter (fun e => e < min s d)
  let B := r.divisors.filter (fun e => s * e < d)
  let C := B.image (fun e => s * e)
  let D := (r * s).divisors.filter (fun e => e < d)
  have small : min s d ≤ 1 + ∑ e ∈ A, e := by
    simpa only [one_mul, A] using
      scaled_gap r 1 (min s d) h (by rw [one_mul]; exact (min_le_left _ _).trans hs)
  have subA : A ⊆ D := by
    intro e he
    obtain ⟨he, hl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors he) s, hrs⟩,
      lt_of_lt_of_le hl (min_le_right _ _)⟩
  by_cases hds : d ≤ s
  · rw [min_eq_right hds] at small
    exact small.trans (Nat.add_le_add_left (sum_le_sum_of_subset subA) _)
  rw [min_eq_left (le_of_not_ge hds)] at small
  have htotal : r ≤ 1 + ∑ e ∈ r.divisors, e :=
    (h r (Nat.mem_divisors_self r hr)).trans
      (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)
  have large : d ≤ s + ∑ e ∈ C, e := by
    have inj : Set.InjOn (fun e : ℕ => s * e) B := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left sp hab
    unfold C
    rw [sum_image inj]
    apply scaled_gap r s d h
    exact (Nat.divisor_le hd).trans ((Nat.mul_comm r s).le.trans
      (Nat.mul_le_mul_left s htotal))
  have subC : C ⊆ D := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨he, hl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [mul_comm s e]; exact mul_dvd_mul (Nat.dvd_of_mem_divisors he) (dvd_refl s),
       hrs⟩, hl⟩
  have dis : Disjoint A C := by
    refine disjoint_left.mpr ?_
    intro x hx hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    have hl := lt_of_lt_of_le (mem_filter.mp hx).2 (min_le_left s d)
    exact hl.not_ge (Nat.le_mul_of_pos_right s
      (Nat.pos_of_mem_divisors (mem_filter.mp he).1))
  have cover : (∑ e ∈ A ∪ C, e) ≤ ∑ e ∈ D, e :=
    sum_le_sum_of_subset (union_subset subA subC)
  rw [sum_union dis] at cover
  exact large.trans ((Nat.add_le_add_right small _).trans
    ((Nat.add_assoc 1 _ _).le.trans (Nat.add_le_add_left cover _)))
