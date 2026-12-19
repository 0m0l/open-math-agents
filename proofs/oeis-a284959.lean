import OMAStatements.S_oeis_a284959

/-!
Kimberling's conjecture for OEIS A284959: `a(n) / n → (3 + s) / 2` with `s = √13`.

Write `E w = (5 + s) * (number of zeros of w) + (-6) * length w`. One application of the morphism
`0 → 10, 1 → 000` multiplies `E` by `((1 / 2) + (-1 / 2) * s)`, so the squared morphism `tau` multiplies it by a
factor in `[0, 2]`, while every letter grows into at least `5` letters. A prefix of `tau w` of
length `N` is `tau` of a prefix of `w` of length `N' ≤ N / 5`, followed by fewer than `6`
letters, so `D N = E (prefix of length N of the limiting word)` satisfies
`|D N| ≤ 2 |D N'| + 30`. Iterating `k` times gives
`2 ^ k * |D N| + 30 * 2 ^ k ≤ 6 N + 36 * 8 ^ k`.

If the `n`-th one is at position `m`, then `D m = ((-1) + s) m - (5 + s) n`, and the
bound above (with `k` large, then `n` large) gives the limit.
-/

namespace OMA.A284959Proof

open OMA.S_oeis_a284959

noncomputable abbrev s : ℝ := Real.sqrt 13

theorem s2 : s * s = 13 := Real.mul_self_sqrt (by norm_num)

theorem s0 : 3 < s ∧ s < 4 := by
  have := s2
  have := Real.sqrt_nonneg 13
  constructor <;> nlinarith

/-- The eigenfunctional of the morphism for its small eigenvalue. -/
noncomputable def E (w : List ℕ) : ℝ := (5 + s) * (w.count 0 : ℝ) + (-6) * w.length

/-- The squared morphism. -/
def tau (w : List ℕ) : List ℕ := (w.flatMap sigma).flatMap sigma

theorem E_nil : E [] = 0 := by simp [E]

theorem E_append (u v : List ℕ) : E (u ++ v) = E u + E v := by
  simp only [E, List.count_append, List.length_append]; push_cast; ring

theorem E_abs_le (w : List ℕ) : |E w| ≤ 6 * w.length := by
  have h : ((w.count 0 : ℕ) : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  have h0 : (0 : ℝ) ≤ (w.count 0 : ℕ) := by positivity
  have h1 := sub_nonneg.2 h
  obtain ⟨h2, h3⟩ := s0
  unfold E
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 - ((5 + s) + (-6))) h0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 6 + ((5 + s) + (-6))) h0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 6 - (-6)) h1,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 6 + (-6)) h1]

theorem E_take_le (w : List ℕ) (N : ℕ) : |E (w.take N)| ≤ 6 * N := by
  have h1 := E_abs_le (w.take N)
  have h2 : ((w.take N).length : ℝ) ≤ N := by
    have : (w.take N).length ≤ N := by simp
    exact_mod_cast this
  linarith

theorem E_sigma (x : ℕ) : E (sigma x) = ((1 / 2) + (-1 / 2) * s) * E [x] := by
  rcases x with _ | x
  · show (5 + s) * ((1 : ℕ) : ℝ) + (-6) * ((2 : ℕ) : ℝ)
      = ((1 / 2) + (-1 / 2) * s) * ((5 + s) * ((1 : ℕ) : ℝ) + (-6) * ((1 : ℕ) : ℝ))
    push_cast; linear_combination (1 / 2 : ℝ) * s2
  · show (5 + s) * ((3 : ℕ) : ℝ) + (-6) * ((3 : ℕ) : ℝ)
      = ((1 / 2) + (-1 / 2) * s) * ((5 + s) * ((0 : ℕ) : ℝ) + (-6) * ((1 : ℕ) : ℝ))
    push_cast; linear_combination (0 / 1 : ℝ) * s2

theorem E_flatMap (w : List ℕ) : E (w.flatMap sigma) = ((1 / 2) + (-1 / 2) * s) * E w := by
  induction w with
  | nil => simp [E]
  | cons x w ih =>
    have h : E (x :: w) = E [x] + E w := E_append [x] w
    rw [List.flatMap_cons, E_append, ih, E_sigma, h]; ring

theorem E_tau (w : List ℕ) : E (tau w) = ((1 / 2) + (-1 / 2) * s) ^ 2 * E w := by
  rw [tau, E_flatMap, E_flatMap]; ring

theorem tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau, List.flatMap_append]

theorem len_tau_single (x : ℕ) : 5 ≤ (tau [x]).length ∧ (tau [x]).length ≤ 6 := by
  rcases x with _ | x
  · decide
  · constructor <;> simp [tau, sigma]

theorem len_tau (w : List ℕ) : 5 * w.length ≤ (tau w).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have h : tau (x :: w) = tau [x] ++ tau w := tau_append [x] w
    have := (len_tau_single x).1
    rw [h, List.length_append, List.length_cons]; omega

/-- A prefix of `tau w` is `tau` of a prefix of `w` followed by fewer than `6` letters. -/
theorem dec (w : List ℕ) : ∀ N : ℕ, ∃ N' : ℕ, 5 * N' ≤ N ∧
    |E ((tau w).take N) - ((1 / 2) + (-1 / 2) * s) ^ 2 * E (w.take N')| ≤ 30 := by
  induction w with
  | nil =>
    intro N
    exact ⟨0, by omega, by simp [tau, E]⟩
  | cons x w ih =>
    intro N
    by_cases hN : N < 6
    · refine ⟨0, by omega, ?_⟩
      have h1 := E_take_le (tau (x :: w)) N
      have h2 : (N : ℝ) ≤ 5 := by exact_mod_cast (by omega : N ≤ 5)
      simp only [List.take_zero, E_nil, mul_zero, sub_zero]
      linarith
    · obtain ⟨l8, l12⟩ := len_tau_single x
      obtain ⟨N', h8, hE⟩ := ih (N - (tau [x]).length)
      refine ⟨N' + 1, by omega, ?_⟩
      have ht : (tau (x :: w)).take N = tau [x] ++ (tau w).take (N - (tau [x]).length) := by
        have h : tau (x :: w) = tau [x] ++ tau w := tau_append [x] w
        rw [h, List.take_append, List.take_of_length_le (by omega)]
      have e2 : E (x :: w.take N') = E [x] + E (w.take N') := E_append [x] _
      have key : ∀ c p q r : ℝ, c * p + q - c * (p + r) = q - c * r := fun c p q r => by ring
      rw [ht, List.take_succ_cons, E_append, E_tau, e2, key]
      exact hE

theorem iter_succ (j : ℕ) : iter (j + 1) = tau (iter j) := by
  simp only [iter, tau]
  exact Function.iterate_succ_apply' _ _ _

/-- `E` of every prefix of every iterate is small. -/
theorem bound : ∀ k j N : ℕ,
    (2 : ℝ) ^ k * |E ((iter j).take N)| + 30 * 2 ^ k ≤ 6 * N + 36 * 8 ^ k := by
  intro k
  induction k with
  | zero =>
    intro j N
    have := E_take_le (iter j) N
    norm_num
    linarith
  | succ k ih =>
    intro j N
    have p0 : (0 : ℝ) < 2 ^ k := by positivity
    have p8 : (0 : ℝ) < 8 ^ k := by positivity
    have p1 : (2 : ℝ) ^ k ≤ 8 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have e2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have e8 : (8 : ℝ) ^ (k + 1) = 8 * 8 ^ k := by ring
    have hN : (0 : ℝ) ≤ N := by positivity
    cases j with
    | zero =>
      have h := E_abs_le ((iter 0).take N)
      have h2 : (((iter 0).take N).length : ℝ) ≤ 1 := by
        have : ((iter 0).take N).length ≤ 1 := by simp [iter]
        exact_mod_cast this
      have h3 : |E ((iter 0).take N)| ≤ 6 := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 p0.le
      rw [e2, e8]
      nlinarith
    | succ j =>
      obtain ⟨N', h8, hE⟩ := dec (iter j) N
      have hi := ih j N'
      rw [iter_succ]
      have a1 : |E ((tau (iter j)).take N)| ≤ 2 * |E ((iter j).take N')| + 30 := by
        have h := abs_sub_abs_le_abs_sub (E ((tau (iter j)).take N))
          (((1 / 2) + (-1 / 2) * s) ^ 2 * E ((iter j).take N'))
        rw [abs_mul, abs_of_nonneg (sq_nonneg ((1 / 2) + (-1 / 2) * s))] at h
        obtain ⟨h2, h3⟩ := s0
        have hq : ((1 / 2) + (-1 / 2) * s) ^ 2 ≤ 2 := by nlinarith [s2]
        linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (E ((iter j).take N')))]
      have h8' : (5 : ℝ) * N' ≤ N := by exact_mod_cast h8
      have hN' : (0 : ℝ) ≤ N' := by positivity
      have a2 := mul_le_mul_of_nonneg_left a1 p0.le
      rw [e2, e8]
      nlinarith

theorem tau_prefix {u v : List ℕ} (h : u <+: v) : tau u <+: tau v := by
  obtain ⟨t, rfl⟩ := h
  rw [tau_append]
  exact List.prefix_append _ _

theorem iter_prefix_succ (j : ℕ) : iter j <+: iter (j + 1) := by
  induction j with
  | zero => exact ⟨[0, 1, 0, 1, 0], by decide⟩
  | succ j ih =>
    rw [iter_succ j, iter_succ (j + 1)]
    exact tau_prefix ih

theorem iter_prefix {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (iter_prefix_succ K)

theorem len_iter (j : ℕ) : j + 1 ≤ (iter j).length := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have := len_tau (iter j)
    rw [iter_succ]; omega

/-- The letter at position `N + 1` can be read off any later iterate. -/
theorem letter (N K : ℕ) (hK : N + 1 ≤ K) (h : N < (iter K).length) :
    A284957 (N + 1) = (iter K)[N] := by
  have hl : N < (iter (N + 1)).length := by have := len_iter (N + 1); omega
  unfold A284957
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hl]
  exact (iter_prefix hK).getElem hl

theorem le1 (K : ℕ) : ∀ y ∈ iter K, y ≤ 1 := by
  cases K with
  | zero => simp [iter]
  | succ K =>
    rw [iter_succ]
    intro y hy
    simp only [tau, List.mem_flatMap] at hy
    obtain ⟨x, -, hx⟩ := hy
    rcases x with _ | x <;> simp [sigma] at hx <;> omega

/-- The positions of ones. -/
abbrev P : ℕ → Prop := fun i => 1 ≤ i ∧ A284957 i = 1

theorem cnt (K : ℕ) : ∀ N : ℕ, N ≤ K →
    Nat.count P (N + 1) + ((iter K).take N).count 0 = N := by
  intro N
  induction N with
  | zero => intro _; simp [Nat.count_succ]
  | succ N ih =>
    intro hN
    have hlen : N < (iter K).length := by have := len_iter K; omega
    have h1 := le1 K _ (List.getElem_mem hlen)
    have ih' := ih (by omega)
    rw [Nat.count_succ, List.take_succ_eq_append_getElem hlen, List.count_append,
      List.count_singleton]
    rw [← letter N K hN hlen] at h1 ⊢
    generalize Nat.count P (N + 1) = c at ih' ⊢
    generalize ((iter K).take N).count 0 = z at ih' ⊢
    obtain h | h : A284957 (N + 1) = 0 ∨ A284957 (N + 1) = 1 := by omega
    · have hp : ¬ P (N + 1) := fun hp => by have := hp.2; omega
      rw [if_neg hp, h]
      show c + 0 + (z + 1) = N + 1
      omega
    · have hp : P (N + 1) := ⟨by omega, h⟩
      rw [if_pos hp, h]
      show c + 1 + (z + 0) = N + 1
      omega

theorem cntE (N : ℕ) :
    E ((iter N).take N) = ((-1) + s) * N - (5 + s) * (Nat.count P (N + 1) : ℝ) := by
  have hlen : N ≤ (iter N).length := by have := len_iter N; omega
  have h := cnt N N le_rfl
  have h' : ((((iter N).take N).count 0 : ℕ) : ℝ) = N - (Nat.count P (N + 1) : ℝ) := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h
  rw [E, List.length_take, Nat.min_eq_left hlen, h']; ring

theorem boundP (k N : ℕ) :
    (2 : ℝ) ^ k * |((-1) + s) * N - (5 + s) * (Nat.count P (N + 1) : ℝ)| + 30 * 2 ^ k
      ≤ 6 * N + 36 * 8 ^ k := by
  rw [← cntE]; exact bound k N N

theorem infinite_P : (Set.ofPred P).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set c := hfin.toFinset.card with hc
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℝ) = 8 * c + 1844 := ⟨8 * c + 1844, by push_cast; ring⟩
  have h1 := Nat.count_le_card hfin (m + 1)
  have h2 := boundP 3 m
  have h3 := le_abs_self (((-1) + s) * m - (5 + s) * (Nat.count P (m + 1) : ℝ))
  have h1' : (Nat.count P (m + 1) : ℝ) ≤ c := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ Nat.count P (m + 1) := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hc0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨s2', s3'⟩ := s0
  rw [show (2 : ℝ) ^ 3 = 8 by norm_num, show (8 : ℝ) ^ 3 = 512 by norm_num] at h2
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((-1) + s) - 2) hm0,
    mul_nonneg (by linarith : (0 : ℝ) ≤ 9 - (5 + s)) h0]

theorem count_a (n : ℕ) (hn : 1 ≤ n) : Nat.count P (a n + 1) = n := by
  have h1 : Nat.count P (a n) = n - 1 := Nat.count_nth_of_infinite infinite_P (n - 1)
  have h2 : P (a n) := Nat.nth_mem_of_infinite infinite_P (n - 1)
  rw [Nat.count_succ, h1, if_pos h2]; omega

theorem key (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (2 : ℝ) ^ k * |((-1) + s) * a n - (5 + s) * n| + 30 * 2 ^ k ≤ 6 * a n + 36 * 8 ^ k := by
  have h := boundP k (a n)
  rw [count_a n hn] at h
  exact h

end OMA.A284959Proof

open OMA.A284959Proof OMA.S_oeis_a284959 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284959.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (42 / ε) 6) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (72 * ((2 : ℝ) ^ k) ^ 2 / ε)
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hR := key n hn1 k
  have h8 : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at hR
  generalize (2 : ℝ) ^ k = t at hk hn0 hR
  have ht4 : 6 < t := lt_of_le_of_lt (le_max_right _ _) hk
  have ht8 : 42 / ε < t := lt_of_le_of_lt (le_max_left _ _) hk
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s2', s3'⟩ := s0
  generalize hx : (a n : ℝ) - (3 + s) / 2 * n = x
  have ha : (a n : ℝ) = x + (3 + s) / 2 * n := by rw [← hx]; ring
  have hd : ((-1) + s) * a n - (5 + s) * n = ((-1) + s) * x := by
    rw [← hx]; linear_combination ((1 / 2 : ℝ) * (n : ℝ)) * s2
  rw [hd, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < ((-1) + s)), ha] at hR
  have hx0 := abs_nonneg x
  have hle := le_abs_self x
  have ht0 : (0 : ℝ) < t := by linarith
  have hPm : (0 : ℝ) ≤ ((-1) + s) - 2 := by linarith
  have hL : (3 + s) / 2 * n ≤ (7 / 2) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hnn.le
  have h2 : t * |x| ≤ 21 * n + 36 * t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg ht0.le hx0) hPm, mul_nonneg hx0 (sub_nonneg.2 ht4.le)]
  have e1 : 42 < t * ε := (div_lt_iff₀ hε).1 ht8
  have e2 : 72 * t ^ 2 < n * ε := lt_trans ((div_lt_iff₀ hε).1 hn0) (by nlinarith)
  rw [Real.dist_eq]
  have hq : (a n : ℝ) / n - (3 + s) / 2 = x / n := by rw [← hx]; field_simp
  rw [hq, abs_div, abs_of_pos hnn, div_lt_iff₀ hnn]
  by_contra hcon
  rw [not_lt] at hcon
  have h3 := mul_le_mul_of_nonneg_left hcon ht0.le
  nlinarith [mul_pos (sub_pos.2 e1) hnn, mul_pos (sub_pos.2 e2) ht0]
