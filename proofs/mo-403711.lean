import OMAStatements.S_mo_403711

open OMA.S_mo_403711

private def alternating : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * alternating n + 1

private lemma alternating_eq (n : ℕ) : alternating n = (4 ^ n - 1) / 3 := by
  have h : 3 * alternating n + 1 = 4 ^ n := by
    induction n with
    | zero => simp [alternating]
    | succ n ih =>
      simp only [alternating, pow_succ]
      omega
  omega

private noncomputable def difference (p : ℝ) :
    ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | j + 1, f, i => difference p j f (i + 1) - (1 + (j : ℝ) * p) * difference p j f i

private lemma difference_shift (p q : ℝ) (A : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (base : ∀ h, A 0 h = F h)
    (step : ∀ i h, A (i + 1) h = p * A i h + A i (h + 1) + q * F (i + h + 1)) :
    ∀ j h, difference p (j + 1) (fun i => A i h) 0 =
      difference p j F (h + 1) - (1 - p) * difference p j F h +
        q * ((j : ℝ) + 1) * difference p j F (h + 1) := by
  have step' (j i h : ℕ) : difference p j (fun k => A k h) (i + 1) =
      p * difference p j (fun k => A k h) i + difference p j (fun k => A k (h + 1)) i +
        q * difference p j F (i + h + 1) := by
    induction j generalizing i h with
    | zero => exact step i h
    | succ j ih =>
      simp only [difference]
      rw [ih (i + 1) h, ih i h, show i + 1 + h + 1 = i + h + 1 + 1 by omega]
      ring
  intro j
  induction j with
  | zero =>
    intro h
    simp only [difference, zero_add, Nat.cast_zero, zero_mul, add_zero, step, base]
    ring
  | succ j ih =>
    intro h
    conv_lhs => rw [difference, step' (j + 1) 0 h]
    rw [ih (h + 1), ih h]
    simp only [zero_add, Nat.cast_succ, difference]
    ring

private noncomputable def c (t : ℝ) (h : ℕ) : ℝ :=
  ((h : ℝ) + 1) * (1 + t * h / 2)

private noncomputable def value (t : ℝ) (n h : ℕ) : ℝ :=
  (row n h).eval (t - 1)

private lemma value_zero (t : ℝ) (n : ℕ) :
    value t (n + 1) 0 = value t n 1 := by
  simp [value, row, weight]

private lemma value_succ (t : ℝ) (n h : ℕ) :
    value t (n + 1) (h + 1) =
      value t (n + 1) h + c t (h + 1) * value t n (h + 2) := by
  simp only [value, row, Finset.sum_range_succ (n := h + 1),
    Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  simp only [weight, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  congr 1
  simp only [c, Nat.cast_succ]
  ring

private noncomputable def walk (t : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ n then value t (n - j) (2 * j) else 0

private lemma walk_zero (t : ℝ) (n : ℕ) :
    walk t (n + 1) 0 = walk t n 0 + c t 1 * walk t n 1 := by
  cases n with
  | zero => simp [walk, value, row, weight]
  | succ n =>
    simp only [walk, Nat.sub_zero, mul_zero, Nat.le_add_left,
      Nat.succ_sub_one, if_true]
    rw [value_zero, value_succ t n 0]

private lemma walk_succ (t : ℝ) (n j : ℕ) :
    walk t (n + 1) (j + 1) = walk t n j +
      (c t (2 * j + 1) + c t (2 * (j + 1))) * walk t n (j + 1) +
      c t (2 * (j + 1)) * c t (2 * (j + 1) + 1) * walk t n (j + 2) := by
  rcases lt_trichotomy n j with h | heq | h
  · simp [walk, show ¬ j + 1 ≤ n + 1 by omega, show ¬ j ≤ n by omega,
      show ¬ j + 1 ≤ n by omega, show ¬ j + 2 ≤ n by omega]
  · subst n
    simp [walk, value, row, show ¬ j + 1 ≤ j by omega, show ¬ j + 2 ≤ j by omega]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
    subst n
    have firstIndex : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    have he (m : ℕ) : value t (m + 1) (2 * (j + 1)) =
        value t (m + 1) (2 * j) + c t (2 * j + 1) * value t m (2 * (j + 1)) +
          c t (2 * (j + 1)) * value t m (2 * (j + 1) + 1) := by
      conv_lhs => rw [firstIndex, value_succ, value_succ t m (2 * j)]
      rw [← firstIndex]
      congr 1
    have hw : walk t (j + 1 + k + 1) (j + 1) = value t (k + 1) (2 * (j + 1)) := by
      simp [walk, show j + 1 ≤ j + 1 + k + 1 by omega,
        show j + 1 + k + 1 - (j + 1) = k + 1 by omega]
    have hv : walk t (j + 1 + k) j = value t (k + 1) (2 * j) := by
      simp [walk, show j ≤ j + 1 + k by omega, show j + 1 + k - j = k + 1 by omega]
    have hu : walk t (j + 1 + k) (j + 1) = value t k (2 * (j + 1)) := by
      simp [walk, show j + 1 ≤ j + 1 + k by omega,
        show j + 1 + k - (j + 1) = k by omega]
    rw [hw, hv, hu, he]
    cases k with
    | zero =>
      simp [walk, value, row, show ¬ j + 2 ≤ j + 1 by omega]
      ring
    | succ k =>
      rw [value_succ]
      simp [walk, show j + 2 ≤ j + 1 + (k + 1) by omega,
        show j + 1 + (k + 1) - (j + 2) = k by omega,
        show 2 * (j + 1) + 2 = 2 * (j + 2) by omega]
      ring

private noncomputable def down (p q : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (1 + j * p) * (p + q * (1 + j * p))

private noncomputable def scale (p q : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, down p q k

private lemma sequence_eval (a : ℕ → ℝ) (p q t : ℝ)
    (hparams : (p = 2 ∧ q = t) ∨ (p = t ∧ q = 2))
    (hzero : a 0 = 1) (hodd : ∀ n, a (2 * n + 1) = a n)
    (heven : ∀ i b, a (2 ^ (i + 1) * (2 * b + 1)) =
      p * a (2 ^ i * (2 * b + 1)) + q * a (2 ^ (i + 1) * b) +
        a (2 ^ i * (4 * b + 1))) (n : ℕ) :
    a (alternating n) = value t n 0 := by
  let F (n i : ℕ) := a (2 ^ i * alternating n)
  let A (n i h : ℕ) := a (2 ^ i * (2 ^ (h + 1) * alternating n + 1))
  have base (n h : ℕ) : A n 0 h = F n h := by
    simp only [A, F, pow_zero, one_mul, pow_succ]
    rw [show 2 ^ h * 2 * alternating n = 2 * (2 ^ h * alternating n) by ring, hodd]
  have step (n i h : ℕ) : A n (i + 1) h =
      p * A n i h + A n i (h + 1) + q * F n (i + h + 1) := by
    have hx : 2 * (2 ^ h * alternating n) = 2 ^ (h + 1) * alternating n := by
      rw [pow_succ]
      ring
    have hy : 2 ^ (i + 1) * (2 ^ h * alternating n) =
        2 ^ (i + h + 1) * alternating n := by
      rw [show i + h + 1 = (i + 1) + h by omega, pow_add]
      ring
    have hz : 4 * (2 ^ h * alternating n) = 2 ^ (h + 1 + 1) * alternating n := by
      rw [pow_succ, pow_succ]
      ring
    simp only [A, F]
    rw [← hx, heven, hy, hz]
    ring
  have next (n : ℕ) : F (n + 1) = fun i => A n i 1 := by
    funext i
    simp [F, A, alternating]
  have moment₀ (n : ℕ) : difference p 0 (F (n + 1)) 0 =
      difference p 0 (F n) 0 + difference p 1 (F n) 0 := by
    simp [next, difference, base]
  have moment (n j : ℕ) : difference p (j + 1) (F (n + 1)) 0 =
      down p q j * difference p j (F n) 0 +
      (c t (2 * j + 1) + c t (2 * (j + 1))) * difference p (j + 1) (F n) 0 +
      (1 + ((j : ℝ) + 1) * q) * difference p (j + 2) (F n) 0 := by
    rw [next, difference_shift p q (A n) (F n) (base n) (step n)]
    have d1 (k : ℕ) : difference p k (F n) 1 =
        difference p (k + 1) (F n) 0 + (1 + (k : ℝ) * p) * difference p k (F n) 0 := by
      simp [difference]
    have d2 : difference p j (F n) (1 + 1) =
        difference p (j + 1) (F n) 1 + (1 + (j : ℝ) * p) * difference p j (F n) 1 := by
      simp [difference]
    rw [d2, d1 (j + 1), d1 j]
    rcases hparams with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [down, c, Nat.cast_succ, Nat.cast_mul] <;> ring
  have product (j : ℕ) : (1 + (j : ℝ) * q) * down p q j =
      c t (2 * j) * c t (2 * j + 1) := by
    rcases hparams with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [down, c, Nat.cast_succ, Nat.cast_mul] <;> ring
  have initial (j i : ℕ) : difference p (j + 1) (F 0) i = 0 := by
    induction j generalizing i with
    | zero => simp [difference, F, alternating, hzero]
    | succ j ih =>
      rw [difference, ih (i + 1), ih i, mul_zero, sub_zero]
  have compare (n : ℕ) : ∀ j, difference p j (F n) 0 = scale p q j * walk t n j := by
    induction n with
    | zero =>
      intro j
      cases j with
      | zero => simp [scale, walk, value, row, difference, F, alternating, hzero]
      | succ j => simp [initial, walk]
    | succ n ih =>
      intro j
      cases j with
      | zero =>
        rw [moment₀, ih 0, ih 1, walk_zero]
        have h := product 0
        simp [scale, c] at h ⊢
        exact Or.inl h
      | succ j =>
        rw [moment, ih j, ih (j + 1), ih (j + 2), walk_succ]
        have hscale (k : ℕ) : scale p q (k + 1) = scale p q k * down p q k :=
          Finset.prod_range_succ _ _
        rw [hscale (j + 1), hscale j]
        have hp := product (j + 1)
        rw [Nat.cast_succ] at hp
        linear_combination scale p q j * down p q j * walk t n (j + 2) * hp
  simpa [F, difference, scale, walk] using compare n 0

private lemma row_degree (n h : ℕ) : (row n h).natDegree ≤ n := by
  have hw (j : ℕ) : (weight j).natDegree ≤ 1 := by
    unfold weight
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (by simp)
  induction n generalizing h with
  | zero => simp [row]
  | succ n ih =>
    rw [row]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le_of_le (hw j) (ih (j + 1)) |>.trans (by omega)

private lemma value_coeff (t : ℝ) (n : ℕ) :
    value t n 0 = ∑ k ∈ Finset.range (n + 1), (t - 1) ^ (n - k) * T n k := by
  rw [value, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (row_degree n 0))]
  rw [← Finset.sum_range_reflect (fun k => (row n 0).coeff k * (t - 1) ^ k) (n + 1)]
  simp [T, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_403711.main := by
  intro a hzero hodd heven n q
  dsimp only
  rw [← alternating_eq]
  have h₁ := sequence_eval (fun m => a m 2 q) 2 q q (Or.inl ⟨rfl, rfl⟩)
    (hzero 2 q) (fun m => hodd m 2 q) (fun i b => heven i b 2 q) n
  have h₂ := sequence_eval (fun m => a m q 2) q 2 q (Or.inr ⟨rfl, rfl⟩)
    (hzero q 2) (fun m => hodd m q 2) (fun i b => heven i b q 2) n
  exact ⟨h₁.trans h₂.symm, h₂.trans (value_coeff q n)⟩
