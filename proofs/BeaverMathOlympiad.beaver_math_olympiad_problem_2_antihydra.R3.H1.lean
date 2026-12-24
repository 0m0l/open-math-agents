import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3

-- Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R3.H1:
-- Kernel computation of the 4-bit convex Mahler weight bound for N <= 100000.
-- Telescoping W_3 reduces the inequality for N >= 3 to 3 * E(N) >= N + 5, verified via
-- 400 blocks of 250 affine low-bit steps (mod 2^250) with decide +kernel.

private def evBit (a : Nat → Nat) (i : Nat) : Nat :=
  if a i % 2 = 0 then 1 else 0

private def evCnt (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => evCnt a n + evBit a n

private def st : Nat → Nat → Nat → Nat × Nat
  | 0, r, c => (r, c)
  | _ + 1, _, 0 => (0, 0)
  | k + 1, r, c + 1 => st k (3 * r / 2) (if r % 2 = 0 then c + 3 else c)

private def go (p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | _ + 1, _, 0 => 0
  | m + 1, a, c + 1 =>
    let s := st 250 (a % p) (c + 1)
    go p q m (q * (a / p) + s.1) s.2

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3.H1 := by
  intro a h0 ha N hN
  have hsum_app : ∀ (l₁ l₂ : List Nat), (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_assoc]
  have hterm : ∀ (k w : Nat), (if a k % 2 = 0 then w else 0) = w * evBit a k := by
    intro k w
    unfold evBit
    split <;> omega
  have htel : ∀ n : Nat,
      ((List.range n).map (fun i =>
        (if a i % 2 = 0 then 9 else 0) + (if a (i + 1) % 2 = 0 then 6 else 0) +
        (if a (i + 2) % 2 = 0 then 4 else 0) + (if a (i + 3) % 2 = 0 then 8 else 0))).sum +
        (18 * evBit a 0 + 12 * evBit a 1 + 8 * evBit a 2) =
      27 * evCnt a n + (18 * evBit a n + 12 * evBit a (n + 1) + 8 * evBit a (n + 2)) := by
    intro n
    induction n with
    | zero => simp [evCnt]
    | succ n ih =>
      rw [List.range_succ, List.map_append, hsum_app, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero,
          hterm n 9, hterm (n + 1) 6, hterm (n + 2) 4, hterm (n + 3) 8, evCnt]
      have h11 : n + 1 + 1 = n + 2 := rfl
      have h12 : n + 1 + 2 = n + 3 := rfl
      rw [h11, h12]
      omega
  have ha1 : a 1 = 12 := by rw [ha 0, h0]
  have ha2 : a 2 = 18 := by rw [ha 1, ha1]
  have ha3 : a 3 = 27 := by rw [ha 2, ha2]
  have he0 : evBit a 0 = 1 := by simp [evBit, h0]
  have he1 : evBit a 1 = 1 := by simp [evBit, ha1]
  have he2 : evBit a 2 = 1 := by simp [evBit, ha2]
  have he3 : evBit a 3 = 0 := by simp [evBit, ha3]
  have hE1 : evCnt a 1 = 1 := by simp [evCnt, he0]
  have hE2 : evCnt a 2 = 2 := by simp [evCnt, he0, he1]
  have hE3 : evCnt a 3 = 3 := by simp [evCnt, he0, he1, he2]
  have htN := htel N
  rw [he0, he1, he2] at htN
  by_cases hN3 : N < 3
  · match N, hN3, htN with
    | 0, _, _ => omega
    | 1, _, ht1 => rw [hE1, he1, he2, he3] at ht1; omega
    | 2, _, ht2 => rw [hE2, he2, he3] at ht2; omega
  · have hs : ∀ (k m q r c : Nat),
        a m = 2 ^ k * q + r → 3 * evCnt a m = m + 4 + c → 0 < (st k r c).2 →
        a (m + k) = 3 ^ k * q + (st k r c).1 ∧
        3 * evCnt a (m + k) = m + k + 4 + (st k r c).2 ∧
        ∀ i ≤ k, m + i + 5 ≤ 3 * evCnt a (m + i) := by
      intro k
      induction k with
      | zero =>
        intro m q r c h1 h2 h3
        simp [st] at h3 ⊢
        exact ⟨by simpa using h1, h2, by omega⟩
      | succ k ih =>
        intro m q r c h1 h2 h3
        cases c with
        | zero => simp [st] at h3
        | succ c =>
          have ep : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [Nat.pow_succ]; ac_rfl
          have hpar : a m % 2 = r % 2 := by rw [h1, ep]; omega
          obtain ⟨hA, hB, hC⟩ := ih (m + 1) (3 * q) (3 * r / 2) _
            (by rw [ha, h1, ep, show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ac_rfl]; omega)
            (by rw [evCnt, evBit, hpar]; split <;> omega) h3
          rw [Nat.add_succ, ← Nat.succ_add]
          exact ⟨by rw [hA, st, Nat.pow_succ, show 3 ^ k * 3 * q = 3 ^ k * (3 * q) by ac_rfl],
            hB, fun i hi => by
              cases i with
              | zero => simp; omega
              | succ i =>
                have h := hC i (by omega)
                rw [show m + 1 + i = m + (i + 1) by omega] at h
                omega⟩
    have hg : ∀ (m t c : Nat),
        3 * evCnt a t = t + 4 + c → 0 < go (2 ^ 250) (3 ^ 250) m (a t) c →
        ∀ i ≤ m * 250, t + i + 5 ≤ 3 * evCnt a (t + i) := by
      intro m
      induction m with
      | zero =>
        intro t c hc hp i hi
        simp [go, show i = 0 by omega] at hp ⊢
        omega
      | succ m ih =>
        intro t c hc hp i hi
        cases c with
        | zero => simp [go] at hp
        | succ c =>
          rw [go] at hp
          obtain ⟨hA, hB, h1⟩ := hs 250 t (a t / 2 ^ 250) (a t % 2 ^ 250) (c + 1)
            (Nat.div_add_mod _ _).symm hc
            (Nat.pos_of_ne_zero fun h => by rw [h] at hp; cases m <;> simp [go] at hp)
          rw [← hA] at hp
          exact if h : i ≤ 250 then h1 i h else by
            simpa [show t + 250 + (i - 250) = t + i by omega] using
              ih (t + 250) _ hB hp (i - 250) (by omega)
    have hge := hg 400 3 2 (by rw [hE3]) (by rw [ha3]; decide +kernel) (N - 3) (by omega)
    have hsub : 3 + (N - 3) = N := by omega
    rw [hsub] at hge
    omega
