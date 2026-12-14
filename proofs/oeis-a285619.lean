import OMAStatements.S_oeis_a285619

/-!
Kimberling's conjecture for OEIS A285619: `a(n) / n → 2`.

Write `E w = 2 * (number of zeros of w) - length w` for the imbalance of a word. One application
of the morphism `0 → 11, 1 → 1000` multiplies `E` by `-2`, so the squared morphism `tau`
multiplies it by `4`, while every letter grows into at least `8` letters. A prefix of `tau w` of
length `N` is `tau` of a prefix of `w` of length `N' ≤ N / 8`, followed by fewer than `10` letters,
so the imbalance `D N` of the prefix of length `N` of the limiting word satisfies
`|D N| ≤ 4 |D N'| + 9`. Iterating `k` times gives `2 ^ k * |D N| + 3 * 2 ^ k ≤ N + 4 * 8 ^ k`.

Every letter is `0` or `1`, so if the `n`-th one is at position `m`, then `D m = m - 2 n`, and the bound above (with `k` large,
then `n` large) gives `|m - 2 n| < ε n`.
-/

namespace OMA.A285619Proof

open OMA.S_oeis_a285619

/-- Twice the number of zeros minus the length. -/
def E (w : List ℕ) : ℤ := 2 * (w.count 0 : ℤ) - w.length

/-- The squared morphism. -/
def tau (w : List ℕ) : List ℕ := (w.flatMap sigma).flatMap sigma

theorem E_nil : E [] = 0 := by simp [E]

theorem E_append (u v : List ℕ) : E (u ++ v) = E u + E v := by
  simp only [E, List.count_append, List.length_append]; push_cast; ring

theorem E_abs_le (w : List ℕ) : |E w| ≤ w.length := by
  have h := List.count_le_length (a := 0) (l := w)
  unfold E
  rw [abs_le]
  constructor <;> omega

theorem E_take_le (w : List ℕ) (N : ℕ) : |E (w.take N)| ≤ N := by
  have h1 := E_abs_le (w.take N)
  have h2 : ((w.take N).length : ℤ) ≤ N := by
    have : (w.take N).length ≤ N := by simp
    exact_mod_cast this
  linarith

theorem E_sigma (x : ℕ) : E (sigma x) = -2 * E [x] := by
  rcases x with _ | x
  · decide
  · simp [E, sigma]

theorem E_flatMap (w : List ℕ) : E (w.flatMap sigma) = -2 * E w := by
  induction w with
  | nil => simp [E]
  | cons x w ih =>
    have h : E (x :: w) = E [x] + E w := E_append [x] w
    rw [List.flatMap_cons, E_append, ih, E_sigma, h]; ring

theorem E_tau (w : List ℕ) : E (tau w) = 4 * E w := by
  rw [tau, E_flatMap, E_flatMap]; ring

theorem tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau, List.flatMap_append]

theorem len_tau_single (x : ℕ) : 8 ≤ (tau [x]).length ∧ (tau [x]).length ≤ 10 := by
  rcases x with _ | x
  · decide
  · constructor <;> simp [tau, sigma]

theorem len_sigma (w : List ℕ) : 2 * w.length ≤ (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have : 2 ≤ (sigma x).length := by rcases x with _ | x <;> simp [sigma]
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- A prefix of `tau w` is `tau` of a prefix of `w` followed by at most nine letters. -/
theorem dec (w : List ℕ) : ∀ N : ℕ, ∃ N' : ℕ, 8 * N' ≤ N ∧
    |E ((tau w).take N) - 4 * E (w.take N')| ≤ 9 := by
  induction w with
  | nil =>
    intro N
    exact ⟨0, by omega, by simp [tau, E]⟩
  | cons x w ih =>
    intro N
    by_cases hN : N < 10
    · refine ⟨0, by omega, ?_⟩
      have h1 := E_take_le (tau (x :: w)) N
      have h2 : (N : ℤ) ≤ 9 := by omega
      simp only [List.take_zero, E_nil, mul_zero, sub_zero]
      linarith
    · obtain ⟨l8, l10⟩ := len_tau_single x
      obtain ⟨N', h8, hE⟩ := ih (N - (tau [x]).length)
      refine ⟨N' + 1, by omega, ?_⟩
      have ht : (tau (x :: w)).take N = tau [x] ++ (tau w).take (N - (tau [x]).length) := by
        have h : tau (x :: w) = tau [x] ++ tau w := tau_append [x] w
        rw [h, List.take_append, List.take_of_length_le (by omega)]
      have e2 : E (x :: w.take N') = E [x] + E (w.take N') := E_append [x] _
      have key : ∀ p q r : ℤ, 4 * p + q - 4 * (p + r) = q - 4 * r := fun p q r => by ring
      rw [ht, List.take_succ_cons, E_append, E_tau, e2, key]
      exact hE

theorem iter_succ1 (j : ℕ) : iter (j + 1) = (iter j).flatMap sigma := by
  simp only [iter]
  exact Function.iterate_succ_apply' _ _ _

theorem iter_succ (j : ℕ) : iter (j + 2) = tau (iter j) := by
  rw [iter_succ1, iter_succ1, tau]

theorem base (j N : ℕ) (hj : j ≤ 1) : |E ((iter j).take N)| ≤ 4 := by
  have h := E_abs_le ((iter j).take N)
  have h2 : (((iter j).take N).length : ℤ) ≤ 4 := by
    have : ((iter j).take N).length ≤ 4 :=
      (List.length_take_le' N _).trans (by interval_cases j <;> decide)
    exact_mod_cast this
  linarith

/-- The imbalance of every prefix of every iterate is small. -/
theorem bound : ∀ k j N : ℕ,
    (2 : ℤ) ^ k * |E ((iter j).take N)| + 3 * 2 ^ k ≤ N + 4 * 8 ^ k := by
  intro k
  induction k with
  | zero =>
    intro j N
    have := E_take_le (iter j) N
    norm_num
    linarith
  | succ k ih =>
    intro j N
    have p0 : (0 : ℤ) < 2 ^ k := by positivity
    have hN : (0 : ℤ) ≤ N := by positivity
    have p1 : (2 : ℤ) ^ k ≤ 8 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have e2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have e8 : (8 : ℤ) ^ (k + 1) = 8 * 8 ^ k := by ring
    have hb : ∀ j, j ≤ 1 →
        (2 : ℤ) ^ (k + 1) * |E ((iter j).take N)| + 3 * 2 ^ (k + 1) ≤ N + 4 * 8 ^ (k + 1) := by
      intro j hj
      have h4 := mul_le_mul_of_nonneg_left (base j N hj) (by positivity : (0 : ℤ) ≤ 2 ^ (k + 1))
      linarith
    rcases j with _ | _ | j
    · exact hb 0 (by omega)
    · exact hb 1 (by omega)
    · obtain ⟨N', h8, hE⟩ := dec (iter j) N
      have hi := ih j N'
      rw [show j + 1 + 1 = j + 2 from rfl, iter_succ]
      have a1 : |E ((tau (iter j)).take N)| ≤ 4 * |E ((iter j).take N')| + 9 := by
        have h := abs_sub_abs_le_abs_sub (E ((tau (iter j)).take N)) (4 * E ((iter j).take N'))
        rw [abs_mul] at h
        norm_num at h
        linarith
      have h8' : (8 : ℤ) * N' ≤ N := by exact_mod_cast h8
      have a2 := mul_le_mul_of_nonneg_left a1 p0.le
      rw [e2, e8]
      nlinarith

theorem sigma_prefix {u v : List ℕ} (h : u <+: v) : u.flatMap sigma <+: v.flatMap sigma := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem iter_prefix_succ (j : ℕ) : iter j <+: iter (j + 1) := by
  induction j with
  | zero => exact ⟨[0, 0, 0], by decide⟩
  | succ j ih =>
    rw [iter_succ1 j, iter_succ1 (j + 1)]
    exact sigma_prefix ih

theorem iter_prefix {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (iter_prefix_succ K)

theorem len_iter (j : ℕ) : j + 1 ≤ (iter j).length := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have := len_sigma (iter j)
    rw [iter_succ1]; omega

theorem le1 (K : ℕ) : ∀ y ∈ iter K, y ≤ 1 := by
  cases K with
  | zero => simp [iter]
  | succ K =>
    rw [iter_succ1]
    intro y hy
    simp only [List.mem_flatMap] at hy
    obtain ⟨x, -, hx⟩ := hy
    rcases x with _ | x <;> simp [sigma] at hx <;> omega

/-- The letter at position `N + 1` can be read off any later iterate. -/
theorem letter (N K : ℕ) (hK : N + 1 ≤ K) (h : N < (iter K).length) :
    A285617 (N + 1) = (iter K)[N] := by
  have hl : N < (iter (N + 1)).length := by have := len_iter (N + 1); omega
  unfold A285617
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hl]
  exact (iter_prefix hK).getElem hl

/-- The positions of ones. -/
abbrev P : ℕ → Prop := fun i => 1 ≤ i ∧ A285617 i = 1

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
    obtain h | h : A285617 (N + 1) = 0 ∨ A285617 (N + 1) = 1 := by omega
    · have hp : ¬ P (N + 1) := fun hp => by have := hp.2; omega
      rw [if_neg hp, h]
      show c + 0 + (z + 1) = N + 1
      omega
    · have hp : P (N + 1) := ⟨by omega, h⟩
      rw [if_pos hp, h]
      show c + 1 + (z + 0) = N + 1
      omega

theorem cntE (N : ℕ) : 2 * (Nat.count P (N + 1) : ℤ) - N = -E ((iter N).take N) := by
  have hlen : N ≤ (iter N).length := by have := len_iter N; omega
  have h := cnt N N le_rfl
  rw [E, List.length_take, Nat.min_eq_left hlen]
  omega

theorem boundP (k N : ℕ) :
    (2 : ℤ) ^ k * |2 * (Nat.count P (N + 1) : ℤ) - N| + 3 * 2 ^ k ≤ N + 4 * 8 ^ k := by
  rw [cntE, abs_neg]; exact bound k N N

theorem infinite_P : (Set.ofPred P).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set c := hfin.toFinset.card with hc
  have h1 := Nat.count_le_card hfin (4 * c + 40 + 1)
  have h2 := boundP 1 (4 * c + 40)
  have h3 := neg_abs_le (2 * (Nat.count P (4 * c + 40 + 1) : ℤ) - (4 * c + 40 : ℕ))
  have h1' : (Nat.count P (4 * c + 40 + 1) : ℤ) ≤ c := by exact_mod_cast h1
  push_cast at h2 h3
  linarith

theorem count_a (n : ℕ) (hn : 1 ≤ n) : Nat.count P (a n + 1) = n := by
  have h1 : Nat.count P (a n) = n - 1 := Nat.count_nth_of_infinite infinite_P (n - 1)
  have h2 : P (a n) := Nat.nth_mem_of_infinite infinite_P (n - 1)
  rw [Nat.count_succ, h1, if_pos h2]; omega

theorem key (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (2 : ℤ) ^ k * |(a n : ℤ) - 2 * n| + 3 * 2 ^ k ≤ a n + 4 * 8 ^ k := by
  have h := boundP k (a n)
  rw [count_a n hn, abs_sub_comm] at h
  exact h

end OMA.A285619Proof

open OMA.A285619Proof OMA.S_oeis_a285619 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285619.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (8 / ε) 2) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (16 * ((2 : ℝ) ^ k) ^ 2 / ε)
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hC := key n hn1 k
  have hR : (2 : ℝ) ^ k * |(a n : ℝ) - 2 * n| + 3 * 2 ^ k ≤ a n + 4 * 8 ^ k := by
    exact_mod_cast hC
  have h8 : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at hR
  generalize (2 : ℝ) ^ k = t at hk hn0 hR
  have ht2 : 2 < t := lt_of_le_of_lt (le_max_right _ _) hk
  have ht8 : 8 / ε < t := lt_of_le_of_lt (le_max_left _ _) hk
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn0' : (n0 : ℝ) < n := by exact_mod_cast hn
  generalize hd : (a n : ℝ) - 2 * n = d at hR
  have ha : (a n : ℝ) = 2 * n + d := by rw [← hd]; ring
  rw [ha] at hR
  have hd0 := abs_nonneg d
  have hle := le_abs_self d
  have h2 : t * |d| ≤ 4 * n + 8 * t ^ 3 := by
    nlinarith [mul_nonneg hd0 (sub_nonneg.2 ht2.le)]
  have e1 : 8 < t * ε := (div_lt_iff₀ hε).1 ht8
  have e2 : 16 * t ^ 2 < n * ε := lt_trans ((div_lt_iff₀ hε).1 hn0) (by nlinarith)
  rw [Real.dist_eq]
  have hq : (a n : ℝ) / n - 2 = d / n := by rw [ha]; field_simp; ring
  rw [hq, abs_div, abs_of_pos hnn, div_lt_iff₀ hnn]
  by_contra hcon
  rw [not_lt] at hcon
  have ht0 : (0 : ℝ) < t := by linarith
  have h3 := mul_le_mul_of_nonneg_left hcon ht0.le
  nlinarith [mul_pos (sub_pos.2 e1) hnn, mul_pos (sub_pos.2 e2) ht0]
