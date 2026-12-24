import OMAStatements.S_oeis_a121255
import Mathlib

namespace A121255Sol

open OMA.S_oeis_a121255

def W (n : ℕ) (s t : Pair) (c : ℕ) : ℤ := (((walks n s).count (t, c) : ℕ) : ℤ)

theorem count_shift (l : List (Pair × ℕ)) (w : ℕ) (t : Pair) (c : ℕ) :
    (l.map fun v => (v.1, w + v.2)).count (t, c) = if w ≤ c then l.count (t, c - w) else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases hw : w ≤ c
    · simp only [hw, if_true]
      congr 1
      have : ((a.1, w + a.2) == (t, c)) = (a == (t, c - w)) := by
        rcases a with ⟨a1, a2⟩
        simp only [beq_eq_decide, Prod.mk.injEq]
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      rw [this]
    · simp only [hw, if_false]
      have : ((a.1, w + a.2) == (t, c)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
        intro _; omega
      simp [this]

theorem Wstep (n : ℕ) (s t : Pair) (c : ℕ) :
    W (n + 1) s t c =
      ((unitSteps s).map fun u => if u.2 ≤ c then W n u.1 t (c - u.2) else 0).sum := by
  unfold W
  rw [walks, List.count_flatMap]
  generalize unitSteps s = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Function.comp]
    rw [ih, count_shift]
    split_ifs <;> rfl

theorem W_zero (s t : Pair) (c : ℕ) : W 0 s t c = if s = t ∧ c = 0 then 1 else 0 := by
  unfold W
  rw [walks, List.count_singleton]
  by_cases h : s = t ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    simp
    intro h1 h2; exact h ⟨h1, h2.symm⟩

theorem us0 : unitSteps 0 = [(0, 0), (3, 5), (12, 5), (15, 0), (0, 6), (12, 9), (0, 6), (3, 9), (0, 0)] := by decide
theorem us3 : unitSteps 3 = [(0, 1), (3, 6), (12, 6), (15, 1), (0, 5), (3, 8)] := by decide
theorem us12 : unitSteps 12 = [(0, 1), (3, 6), (12, 6), (15, 1), (0, 5), (12, 8)] := by decide
theorem us15 : unitSteps 15 = [(0, 0), (3, 5), (12, 5), (15, 0)] := by decide
theorem us5 : unitSteps 5 = [(5, 0)] := by decide
theorem us10 : unitSteps 10 = [(10, 0)] := by decide

def Q (n : ℕ) (m x y : ℤ) : Prop :=
  (5 * W (n+1) 0 0 0 = (0) * m * x + (5) * x + (0) * m * y + (10) * y) ∧
  (5 * W (n+1) 0 15 0 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 3 3 0 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 12 0 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 3 0 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 12 0 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 0 0 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 15 15 0 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 0 3 1 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 12 1 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 0 1 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 3 15 1 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 12 0 1 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 12 15 1 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 15 3 1 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 12 1 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 3 2 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 12 2 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 3 3 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 12 3 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 3 3 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 12 3 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 0 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 15 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 3 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 12 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 3 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 12 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 0 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 15 4 = (0) * m * x + (0) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 3 5 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 0 12 5 = (0) * m * x + (5) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 3 0 5 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 3 15 5 = (0) * m * x + (5) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 0 5 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 12 15 5 = (0) * m * x + (5) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 3 5 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 15 12 5 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 0 3 9 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 0 12 9 = (0) * m * x + (0) * x + (0) * m * y + (5) * y) ∧
  (5 * W (n+1) 15 3 9 = (0) * m * x + (5) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 12 9 = (0) * m * x + (5) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 0 10 = (8) * m * x + (4) * x + (4) * m * y + (0) * y) ∧
  (5 * W (n+1) 0 15 10 = (-4) * m * x + (-2) * x + (8) * m * y + (0) * y) ∧
  (5 * W (n+1) 3 3 10 = (0) * m * x + (10) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 12 12 10 = (0) * m * x + (10) * x + (0) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 0 10 = (-4) * m * x + (-2) * x + (8) * m * y + (0) * y) ∧
  (5 * W (n+1) 15 15 10 = (12) * m * x + (-4) * x + (-4) * m * y + (0) * y)

theorem Q_zero : Q 0 0 0 1 := by
  unfold Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Wstep]; simp [us0, us3, us12, us15, W_zero])

set_option maxHeartbeats 4000000 in
theorem Q_succ (n : ℕ) (m x y : ℤ) (h : Q n m x y) : Q (n+1) (m+1) (x+y) (x+2*y) := by
  unfold Q at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Wstep]; simp only [us0, us3, us12, us15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceLeDiff, if_true, if_false, Nat.reduceSub, zero_le, Nat.sub_zero, le_refl]; linarith)

theorem Q_all (n : ℕ) : Q n n (Nat.fib (2 * n)) (Nat.fib (2 * n + 1)) := by
  induction n with
  | zero => simpa using Q_zero
  | succ n ih =>
    have h := Q_succ _ _ _ _ ih
    have e1 : ((Nat.fib (2 * (n + 1)) : ℕ) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]; push_cast; ring
    have e2 : ((Nat.fib (2 * (n + 1) + 1) : ℕ) : ℤ) = Nat.fib (2 * n) + 2 * Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, Nat.fib_add_two]; push_cast; ring
    rw [e1, e2]
    push_cast
    exact h

def bd (s : Pair) : Bool := decide (s.val ∈ [1, 2, 4, 6, 7, 8, 9, 11, 13, 14])

def phi (s : Pair) : ℕ := if s.val = 2 ∨ s.val = 8 then 1 else 0

theorem stepfact : ∀ s : Pair, bd s = true → ∀ u ∈ unitSteps s,
    bd u.1 = true ∧ 4 + phi s ≤ u.2 + phi u.1 := by decide

theorem walkfact (n : ℕ) : ∀ s : Pair, bd s = true → ∀ p ∈ walks n s,
    bd p.1 = true ∧ 4 * n + phi s ≤ p.2 + phi p.1 := by
  induction n with
  | zero =>
    intro s hs p hp
    rw [walks, List.mem_singleton] at hp
    subst hp
    exact ⟨hs, by simp⟩
  | succ n ih =>
    intro s hs p hp
    rw [walks, List.mem_flatMap] at hp
    obtain ⟨u, hu, hp⟩ := hp
    rw [List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := stepfact s hs u hu
    obtain ⟨h3, h4⟩ := ih u.1 h1 v hv
    exact ⟨h3, by simp only; omega⟩

theorem small_bad : ∀ s : Pair, bd s = true →
    (s, 10) ∉ walks 0 s ∧ (s, 10) ∉ walks 1 s ∧ (s, 10) ∉ walks 2 s := by decide

theorem bad_zero (n : ℕ) (s : Pair) (hs : bd s = true) : W n s s 10 = 0 := by
  unfold W
  rw [Nat.cast_eq_zero, List.count_eq_zero]
  intro hmem
  obtain ⟨-, h2⟩ := walkfact n s hs _ hmem
  have hn : n ≤ 2 := by simp only at h2; omega
  obtain ⟨a, b, c⟩ := small_bad s hs
  interval_cases n
  · exact a hmem
  · exact b hmem
  · exact c hmem

theorem walks5 (n : ℕ) : walks n 5 = [(5, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walks, us5]; simp [ih]

theorem walks10 (n : ℕ) : walks n 10 = [(10, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walks, us10]; simp [ih]

theorem univ16 : (Finset.univ : Finset Pair) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by
  decide

theorem circ_eq (n : ℕ) : circuits n 10 = W n 0 0 10 + W n 3 3 10 + W n 12 12 10 + W n 15 15 10 := by
  have h5 : W n 5 5 10 = 0 := by unfold W; rw [walks5]; simp
  have h10 : W n 10 10 10 = 0 := by unfold W; rw [walks10]; simp
  have e : circuits n 10 = ∑ s : Pair, W n s s 10 := rfl
  rw [e, univ16]
  simp [h5, h10, bad_zero n 1 (by decide), bad_zero n 2 (by decide), bad_zero n 4 (by decide),
    bad_zero n 6 (by decide), bad_zero n 7 (by decide), bad_zero n 8 (by decide),
    bad_zero n 9 (by decide), bad_zero n 11 (by decide), bad_zero n 13 (by decide),
    bad_zero n 14 (by decide)]
  ring

theorem closed (n : ℕ) : circuits n 10 = formula 0 n := by
  cases n with
  | zero =>
    rw [circ_eq]
    simp [W_zero, formula]
  | succ n =>
    rw [circ_eq]
    have h := Q_all n
    unfold Q at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47⟩ := h
    simp only [formula, stride]
    simp only [add_zero]
    linarith

theorem fibs (n : ℕ) : ((Nat.fib (2 * (n + 1)) : ℕ) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) ∧
    ((Nat.fib (2 * (n + 1) + 1) : ℕ) : ℤ) = Nat.fib (2 * n) + 2 * Nat.fib (2 * n + 1) := by
  constructor
  · rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]; push_cast; ring
  · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
      show 2 * n + 1 + 1 = 2 * n + 2 by ring, Nat.fib_add_two]; push_cast; ring

theorem st (n : ℕ) : stride 0 (n + 2) = 3 * stride 0 (n + 1) - stride 0 n := by
  unfold stride
  obtain ⟨a1, a2⟩ := fibs n
  obtain ⟨b1, -⟩ := fibs (n + 1)
  simp only [add_zero]
  rw [show n + 2 = n + 1 + 1 from rfl, b1, a1, a2]
  ring

theorem fsucc (n : ℕ) : formula 0 (n + 1) = 4 * ((n : ℤ) + 1) * stride 0 n := rfl

theorem hd (n : ℕ) : difference (formula 0) n = 0 := by
  unfold difference
  cases n with
  | zero =>
    norm_num [formula, stride]
  | succ k =>
    change formula 0 (k + 4 + 1) - 6 * formula 0 (k + 3 + 1) + 11 * formula 0 (k + 2 + 1)
      - 6 * formula 0 (k + 1 + 1) + formula 0 (k + 1) = 0
    rw [fsucc, fsucc, fsucc, fsucc, fsucc]
    have a2 := st k
    have a3 := st (k + 1)
    have a4 := st (k + 2)
    rw [show k + 2 + 2 = k + 4 from rfl] at a4
    rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at a3
    rw [a4, a3, a2]
    push_cast
    ring

open PowerSeries in
theorem gf : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  have hp : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = series 10 - (6 : ℤ) • (series 10 * X ^ 1)
      + (11 : ℤ) • (series 10 * X ^ 2) - (6 : ℤ) • (series 10 * X ^ 3) + series 10 * X ^ 4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hr : (4 * X ^ 2 * (2 - 3 * X) : S) = (8 : ℤ) • (X ^ 2 : S) - (12 : ℤ) • (X ^ 3 : S) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hs : series 10 = PowerSeries.mk (formula 0) := by
    unfold series
    congr 1
    funext n
    exact closed n
  rw [hp, hr, hs]
  ext n
  simp only [map_sub, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  obtain h | h : n < 4 ∨ 4 ≤ n := lt_or_ge n 4
  · interval_cases n <;> norm_num [formula, stride]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := hd k
    unfold difference at this
    have e1 : 4 + k - 1 = k + 3 := by omega
    have e2 : 4 + k - 2 = k + 2 := by omega
    have e3 : 4 + k - 3 = k + 1 := by omega
    have e4 : 4 + k - 4 = k := by omega
    have e0 : 4 + k = k + 4 := by omega
    rw [e1, e2, e3, e4, e0]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega)]
    simp only [smul_eq_mul, mul_zero, sub_zero]
    linarith

end A121255Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main := by
  have h : (fun n => OMA.S_oeis_a121255.circuits n 10) = OMA.S_oeis_a121255.formula 0 :=
    funext A121255Sol.closed
  refine ⟨?_, A121255Sol.gf, h⟩
  intro n
  rw [h]
  exact A121255Sol.hd n
