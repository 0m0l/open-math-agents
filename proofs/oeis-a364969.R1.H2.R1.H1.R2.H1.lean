import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260479
-- The six auxiliary lemmas through visit_bound are from MMexicann.
-- GearoidDC's desk note 2548170 suggests applying this estimate to H1.
-- The half-frequency bound below improves the constant to 11.
namespace PrefixFrequency364969

open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R1

private lemma esc_zero {n x : ℕ} (h : n < x) : (pre n).count x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle := (bounds (n+1) (by omega)).2
    rw [rank_step, ih (by omega), if_neg (by omega)]

-- An even position and its odd successor can both equal y only when the
-- even position is the y-th occurrence of y. This happens at most once.
private lemma esc_half (n y : ℕ) : 2 * (pre n).count y ≤ n + 4 := by
  have aux (t : ℕ) : 2 * (pre t).count y ≤ t + (if t % 2 = 0 then 2 else 1) +
      (if y ≤ (pre t).count y then 2 else 0) := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases t with _ | t
      · simp [pre]
      by_cases he : (t + 1) % 2 = 0
      · have hr := ih t (by omega)
        rw [if_neg (by omega : t % 2 ≠ 0)] at hr
        rw [rank_step, if_pos he]
        split_ifs at hr ⊢ <;> omega
      rcases t with _ | t
      · have hz := List.count_le_length (l := pre (0+1)) (a := y)
        rw [prefix_size] at hz
        split_ifs <;> omega
      have hr := ih t (by omega)
      rw [if_neg (by omega : t % 2 ≠ 0)] at hr
      rw [rank_step, if_neg he]
      by_cases hit : a (t + 1) = y
      · rw [odd_rank (by omega) (by omega), hit, rank_step, if_pos hit]
        split_ifs at hr ⊢ <;> omega
      · rw [rank_step, if_neg hit]
        split_ifs at hr ⊢ <;> omega
  have hr := aux n
  split_ifs at hr <;> omega

private lemma esc_step (x n t : ℕ) (ht : t < n) :
    (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0)) =
      (∑ y ∈ Finset.range (n+1),
        ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0)) +
      ((if a ((pre (t+1)).count (a (t+1))) = x then 1 else 0) +
       (if (pre (t+1)).count (a (t+1)) = x then 1 else 0)) := by
  let r := (pre (t+1)).count (a (t+1))
  let b := (if a r = x then 1 else 0) + (if r = x then 1 else 0)
  have hm : a (t+1) ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (by have := (bounds (t+1) (by omega)).2; omega)
  have each (y : ℕ) :
      ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0) =
      ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0) +
        if a (t+1) = y then b else 0 := by
    by_cases h : a (t+1) = y
    · subst y
      simp only [b, r, rank_step t, if_true]
      rw [rank_step]
      split_ifs <;> omega
    · simp only [rank_step, if_neg h, Nat.add_zero]
  change (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0)) =
      (∑ y ∈ Finset.range (n+1),
        ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0)) + b
  simp only [each, Finset.sum_add_distrib]
  simp [hm]

-- The rank r at an even position produces r and then a(r).
-- Each such rank is used only once per label.
private lemma esc_cover (x n : ℕ) (hx : 2 < x) :
    (pre n).count x ≤ (∑ y ∈ Finset.range (n+1),
        ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0)) := by
  have aux (t : ℕ) (ht : t ≤ n) : (pre t).count x ≤ (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t-1)).count y)).count x + if x ≤ (pre (t-1)).count y then 1 else 0)) := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases small : t ≤ 2
      · rw [esc_zero (by omega)]
        exact Nat.zero_le _
      by_cases ho : t % 2 = 1
      · obtain ⟨j,rfl⟩ : ∃ j, t = j+1+1 := ⟨t-2, by omega⟩
        have hprev := ih (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hprev
        rw [Nat.add_sub_cancel, esc_step x n j (by omega), rank_step,
          odd_rank (by omega) ho]
        omega
      · obtain ⟨j,rfl⟩ : ∃ j, t = j+1+1+1 := ⟨t-3, by omega⟩
        have hprev := ih (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hprev
        rw [Nat.add_sub_cancel, esc_step x n (j+1) (by omega), esc_step x n j (by omega),
          rank_step (j+1+1) x, rank_step (j+1) x,
          read_even (index := j+1+1) (by omega) (by omega),
          odd_rank (index := j+1) (by omega) (by omega)]
        omega
  cases n with
  | zero => exact aux 0 le_rfl
  | succ n =>
    have hprev := aux (n+1) le_rfl
    rw [Nat.add_sub_cancel] at hprev
    rw [esc_step x (n+1) n (by omega)]
    omega

private lemma esc_sum (n : ℕ) :
    (∑ y ∈ Finset.range (n+1), (pre n).count y) = n := by
  suffices ∀ t ≤ n, (∑ y ∈ Finset.range (n+1), (pre t).count y) = t from this n le_rfl
  intro t ht
  induction t with
  | zero => simp [pre]
  | succ t ih =>
    have hm : a (t+1) ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (by have := (bounds (t+1) (by omega)).2; omega)
    simp only [rank_step, Finset.sum_add_distrib, ih (by omega)]
    simp [hm]

-- Keep three units of slack so that the extra rank in each summand can be
-- absorbed after summing over all the predecessor labels.
private lemma visit_bound (q x : ℕ) (hx : 3*q + 12 ≤ x) (n : ℕ) (hn : x ≤ n) :
    q * ((pre n).count x + 3) ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have each (y : ℕ) :
        n * q * ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0) +
          3 * q * ((pre n).count y) ≤
          n * ((pre n).count y) := by
      let d := (pre n).count y
      have hd : 2*d ≤ n + 4 := esc_half n y
      change n * q * ((pre d).count x + if x ≤ d then 1 else 0) + 3 * q * d ≤ n * d
      by_cases he : x ≤ d
      · have hrec := ih d (by omega) he
        rw [if_pos he]
        have hsmall : 3*d ≤ 2*n := by omega
        nlinarith only [Nat.mul_le_mul_left n hrec, Nat.mul_le_mul_left q hsmall]
      · rw [if_neg he, esc_zero (by omega)]
        simpa using Nat.mul_le_mul_right d (show 3*q ≤ n by omega)
    have hsum := Finset.sum_le_sum (s := Finset.range (n+1)) (fun y _ => each y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      esc_sum] at hsum
    have cover := Nat.mul_le_mul_left (n*q) (esc_cover x n (by omega))

    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith only [cover, hsum]

theorem uniform (n x : ℕ) : x * (pre n).count x ≤ 11 * n := by
  by_cases hn : n < x
  · rw [esc_zero hn, Nat.mul_zero]
    exact Nat.zero_le _
  by_cases hs : x ≤ 17
  · have h := Nat.mul_le_mul_left x (esc_half n x)
    nlinarith only [h, Nat.mul_le_mul_right n hs, show x ≤ n by omega]
  let q := (x - 12) / 3
  have h := visit_bound q x (by dsimp [q]; omega) n (by omega)
  have hq : x ≤ 11 * q := by dsimp [q]; omega
  calc
    _ ≤ (11 * q) * ((pre n).count x + 3) := Nat.mul_le_mul hq (by omega)
    _ ≤ 11 * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h

end PrefixFrequency364969

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R1_H1_R2.H1 :=
  ⟨11, PrefixFrequency364969.uniform⟩
