import OMAStatements.S_oeis_a025482

open OMA.S_oeis_a025482 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025482.main := by
  let b (n : ℕ) := a (3 * n)
  let adv (p x : ℕ) : ℕ := if x % 3 = 0 then x / 3 else p + 3
  have p1 (n : ℕ) : a (3 * n + 1) = b n + 1 := by rw [a]; simp [b]
  have p2 (n : ℕ) : a (3 * n + 2) = b n + 2 := by rw [a]; simp [show (3 * n + 2) % 3 ≠ 0 by omega, p1]
  have stp (n : ℕ) : b (n + 1) = adv (b n) (a (n + 1)) := by
    change a (3 * (n + 1)) = _; rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, a]
    simp [show (3 * n + 2 + 1) % 3 = 0 by omega, show (3 * n + 2 + 1) / 3 = n + 1 by omega, p2, adv]
  have rst (n : ℕ) (h : a n % 3 = 0) : b n = a n / 3 := by cases n with | zero => simp [b, a] | succ n => simp [stp, adv, h]
  let lS (u : ℕ) := adv (adv (u / 3) (u + 1)) (u + 2)
  have ls (n : ℕ) : b (3 * n + 2) = lS (b n) := by
    rw [stp (3 * n + 1), stp (3 * n), p1, p2]; dsimp [lS]
    by_cases h : b n % 3 = 0
    · exact congrArg (fun v => adv (adv v (b n + 1)) (b n + 2)) (rst (3 * n) h)
    · by_cases h1 : (b n + 1) % 3 = 0
      · simp [adv, h1]
      · simp [adv, show (b n + 2) % 3 = 0 by omega]
  let st (n : ℕ) := (b n, b (n + 1))
  have s01 : st 0 = (0, 3) ∧ st 1 = (3, 6) := by norm_num [st, b, a]
  let ch (s : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
    let z := lS s.1; let x := adv z s.2; let y := adv x (s.2 + 1)
    if d = 0 then (z, x) else if d = 1 then (x, y) else (y, adv y (s.2 + 2))
  have cst (n d : ℕ) (hd : d < 3) : st (3 * n + 2 + d) = ch (st n) d := by
    let z := lS (b n); let x := adv z (b (n + 1)); let y := adv x (b (n + 1) + 1)
    have h0 : b (3 * n + 3) = x := by rw [stp (3 * n + 2), ls, show 3 * n + 2 + 1 = 3 * (n + 1) by omega]
    have h1 : b (3 * n + 4) = y := by rw [stp (3 * n + 3), h0, show 3 * n + 3 + 1 = 3 * (n + 1) + 1 by omega, p1]
    have h2 : b (3 * n + 5) = adv y (b (n + 1) + 2) := by rw [stp (3 * n + 4), h1, show 3 * n + 4 + 1 = 3 * (n + 1) + 2 by omega, p2]
    interval_cases d
    · exact Prod.ext (ls n) h0
    · exact Prod.ext h0 h1
    · exact Prod.ext h1 h2
  let sts : List (ℕ × ℕ) :=
    [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 1), (6, 9), (7, 2), (7, 10),
     (8, 3), (8, 11), (9, 4), (9, 12), (10, 5), (11, 14), (12, 15), (14, 1), (15, 2)]
  have cl : ∀ s ∈ sts, ∀ d : Fin 3, ch s d.val ∈ sts := by decide
  have mem (n : ℕ) : st n ∈ sts := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [s01.1]; decide
      | 1 => rw [s01.2]; decide
      | m + 2 =>
        rw [show m + 2 = 3 * (m / 3) + 2 + m % 3 by omega, cst _ _ (by omega)]
        exact cl _ (ih (m / 3) (by omega)) ⟨m % 3, by omega⟩
  refine ⟨?_, fun n => ?_⟩
  · have e1 := cst 0 0 (by decide); have e2 := cst 2 0 (by decide)
    have e3 := cst 8 1 (by decide); have e4 := cst 27 2 (by decide)
    have h : (st 85).1 = 15 := by rw [e4, e3, e2, e1, s01.1]; decide
    exact (p2 85).trans (congrArg (· + 2) h)
  · have sm : ∀ s ∈ sts, s.1 ≤ 15 := by decide
    have h : b (n / 3) ≤ 15 := sm _ (mem (n / 3))
    rw [show n = 3 * (n / 3) + n % 3 by omega]
    have hd : n % 3 < 3 := by omega
    interval_cases n % 3
    · exact h.trans (by decide)
    · rw [p1]; omega
    · rw [p2]; omega
