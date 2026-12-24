import OMAStatements.S_oeis_a218543

-- Problem: A218543, odd numbers on the beanstalk walk (OEIS)
-- Upstream: formal-conjectures statements/oeis-a218543.lean (declaration OMA.S_oeis_a218543.main)
-- Credit: @yhay81
-- popcount (x + 1) ≤ popcount x + 1, so f is monotone; f (2^n) = 2^n - 1 and f x < x for
-- x > 0, so the walk from any x ≥ 2^n first drops below 2^n exactly at 2^n - 1. The ten
-- counts are computed with a fuel-bounded popcount that agrees with the digit sum below 2^11.

namespace OMA.PA218543

open OMA.S_oeis_a218543

theorem pc_rec (x : ℕ) : popcount x = x % 2 + popcount (x / 2) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [popcount]
  · unfold popcount
    rw [Nat.digits_def' (by norm_num) hx, List.sum_cons]

theorem pc_succ_le (x : ℕ) : popcount (x + 1) ≤ popcount x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [pc_rec (x + 1), pc_rec x]
    rcases Nat.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have h1 : (y + y + 1) / 2 = (y + y) / 2 := by omega
      rw [h1]; omega
    · have h1 : (2 * y + 1 + 1) / 2 = (2 * y + 1) / 2 + 1 := by omega
      have h2 : (2 * y + 1) / 2 < 2 * y + 1 := by omega
      have := ih _ h2
      rw [h1]; omega

theorem pc_pos (x : ℕ) (hx : 0 < x) : 1 ≤ popcount x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [pc_rec]
    rcases Nat.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have h := ih ((y + y) / 2) (by omega) (by omega)
      omega
    · omega

theorem pc_pow (n : ℕ) : popcount (2 ^ n) = 1 := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    rw [pc_rec, pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), ih]

theorem f_mono : Monotone f := by
  apply monotone_nat_of_le_succ
  intro x
  have := pc_succ_le x
  unfold f; omega

theorem f_lt (x : ℕ) (hx : 0 < x) : f x < x := by
  have := pc_pos x hx
  unfold f; omega

theorem f_ge (n x : ℕ) (hx : 2 ^ n ≤ x) : 2 ^ n - 1 ≤ f x := by
  have h := f_mono hx
  have : f (2 ^ n) = 2 ^ n - 1 := by unfold f; rw [pc_pow]
  omega

theorem walk (n x : ℕ) (hx : 2 ^ n ≤ x) :
    ∃ t, 1 ≤ t ∧ f^[t] x = 2 ^ n - 1 ∧ ∀ j < t, 2 ^ n ≤ f^[j] x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hpos : 0 < x := lt_of_lt_of_le (Nat.pow_pos (by norm_num : 0 < 2)) hx
    have h1 := f_ge n x hx
    have h2 := f_lt x hpos
    by_cases hc : f x < 2 ^ n
    · refine ⟨1, le_rfl, by simp; omega, fun j hj => ?_⟩
      have : j = 0 := by omega
      subst this; simpa using hx
    · obtain ⟨t, ht1, ht2, ht3⟩ := ih (f x) h2 (by omega)
      refine ⟨t + 1, by omega, by rw [Function.iterate_succ_apply]; exact ht2, ?_⟩
      intro j hj
      rcases j with _ | j
      · simpa using hx
      · rw [Function.iterate_succ_apply]; exact ht3 j (by omega)

/-- Popcount with fuel. -/
def pcF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x % 2 + pcF k (x / 2)

theorem pcF_eq (k x : ℕ) (hx : x < 2 ^ k) : pcF k x = popcount x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this; simp [pcF, popcount]
  | succ k ih =>
    rw [pcF, pc_rec x, ih (x / 2) (by rw [pow_succ] at hx; omega)]

/-- The walk step with the fuel-bounded popcount. -/
def g (x : ℕ) : ℕ := x - pcF 11 x

theorem iter_eq (s : ℕ) (hs : s < 2 ^ 11) (j : ℕ) : f^[j] s = g^[j] s ∧ f^[j] s ≤ s := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h1]
    have ef : f (f^[j] s) = f^[j] s - popcount (f^[j] s) := rfl
    have eg : g (f^[j] s) = f^[j] s - pcF 11 (f^[j] s) := rfl
    refine ⟨by rw [ef, eg, pcF_eq 11 _ (by omega)], by rw [ef]; omega⟩

end OMA.PA218543

open OMA.S_oeis_a218543 OMA.PA218543 in
theorem OMA.solution : type_of% @OMA.S_oeis_a218543.main := by
  refine ⟨fun n => walk n _ (by rw [pow_succ]; omega), ?_⟩
  intro n
  have key : ∀ s, s < 2 ^ 11 → ∀ (m t c : ℕ), 1 ≤ t → g^[t] s = 2 ^ m - 1 →
      (∀ j < t, 2 ^ m ≤ g^[j] s) →
      ((Finset.Icc 1 t).filter fun j => Odd (g^[j] s)).card = c →
      ∃ t, 1 ≤ t ∧ f^[t] s = 2 ^ m - 1 ∧ (∀ j < t, 2 ^ m ≤ f^[j] s) ∧
        ((Finset.Icc 1 t).filter fun j => Odd (f^[j] s)).card = c := by
    intro s hs m t c ht h1 h2 h3
    refine ⟨t, ht, by rw [(iter_eq s hs t).1]; exact h1, fun j hj => by
      rw [(iter_eq s hs j).1]; exact h2 j hj, ?_⟩
    rw [← h3]
    congr 1
    exact Finset.filter_congr fun j _ => by rw [(iter_eq s hs j).1]
  fin_cases n
  · exact key _ (by norm_num) _ 1 _ le_rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key _ (by norm_num) _ 1 _ le_rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key _ (by norm_num) _ 2 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 3 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 5 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 9 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 17 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 30 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 54 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key _ (by norm_num) _ 98 _ (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
