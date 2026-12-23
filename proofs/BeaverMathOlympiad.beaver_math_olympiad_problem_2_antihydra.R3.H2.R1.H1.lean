import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1

-- Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.R3.H2.R1.H1:
-- Proves H1 (3 <= k <= 100000, covering N up to 199923) via direct Syracuse transport
-- and 800 blocks of 250 affine low-bit steps (mod 2^250) with decide +kernel.

private def aSeq : Nat → Nat
  | 0 => 8
  | n + 1 => 3 * aSeq n / 2

private def evBit (i : Nat) : Nat :=
  if aSeq i % 2 = 0 then 1 else 0

private def evCnt : Nat → Nat
  | 0 => 0
  | n + 1 => evCnt n + evBit n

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

private theorem aSeq_ge_8 : ∀ n : Nat, 8 ≤ aSeq n
  | 0 => by decide
  | n + 1 => by have := aSeq_ge_8 n; dsimp [aSeq]; omega

private theorem aSeq_x_step (n : Nat) :
    2 * (aSeq (n + 1) - 1) = 3 * (aSeq n - 1) + if aSeq n % 2 = 0 then 1 else 0 := by
  have h8 := aSeq_ge_8 n
  dsimp [aSeq]
  split <;> omega

private theorem evCnt_mono : ∀ {m n : Nat}, m ≤ n → evCnt m ≤ evCnt n := by
  intro m n h
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m ≤ n
    · have := ih hm; dsimp [evCnt]; omega
    · have hm1 : m = n + 1 := by omega
      subst hm1
      exact Nat.le_refl _

private theorem list_sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem odd_transport : ∀ (j t u : Nat),
    aSeq t - 1 = 2 ^ j * u → u % 2 = 1 →
    aSeq (t + j) - 1 = 3 ^ j * u ∧ evCnt (t + j) = evCnt t := by
  intro j
  induction j with
  | zero =>
    intro t u h _
    simp at h ⊢
    exact h
  | succ j ih =>
    intro t u h hu
    have heven_x : (aSeq t - 1) % 2 = 0 := by
      have h2m : aSeq t - 1 = 2 * (2 ^ j * u) := by rw [h, Nat.pow_succ]; ac_rfl
      rw [h2m]; omega
    have hge8 := aSeq_ge_8 t
    have hodd_a : aSeq t % 2 = 1 := by omega
    have hx := aSeq_x_step t
    rw [if_neg (by omega : ¬ aSeq t % 2 = 0), Nat.add_zero] at hx
    have hnext : aSeq (t + 1) - 1 = 2 ^ j * (3 * u) := by
      rw [h, Nat.pow_succ] at hx
      have : 3 * (2 ^ j * 2 * u) = 2 * (2 ^ j * (3 * u)) := by ac_rfl
      omega
    have h3u_odd : (3 * u) % 2 = 1 := by omega
    obtain ⟨hA, hE⟩ := ih (t + 1) (3 * u) hnext h3u_odd
    have hidx : t + 1 + j = t + (j + 1) := by omega
    rw [hidx] at hA hE
    refine ⟨?_, ?_⟩
    · rw [hA, Nat.pow_succ]; ac_rfl
    · rw [hE, evCnt, evBit, if_neg (by omega : ¬ aSeq t % 2 = 0), Nat.add_zero]

theorem OMA.solution :
    OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1.H1 := by
  intro d u hd0 hu0 hd_pos hu_odd hsyr k hk3 hk_le
  let S : Nat → Nat := fun m => ((List.range m).map d).sum
  have hS_succ : ∀ m, S (m + 1) = S m + d m := by
    intro m
    dsimp [S]
    rw [List.range_succ, List.map_append, list_sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hinv : ∀ m, aSeq (S m) % 2 = 0 ∧ aSeq (S m + 1) - 1 = 2 ^ (d m - 1) * u m ∧ evCnt (S m) = m := by
    intro m
    induction m with
    | zero =>
      have hS0 : S 0 = 0 := rfl
      rw [hS0, hd0, hu0]
      exact ⟨by decide, by decide, by decide⟩
    | succ m ih =>
      obtain ⟨heven_m, hxm, hEm⟩ := ih
      obtain ⟨hAt, hEt⟩ := odd_transport (d m - 1) (S m + 1) (u m) hxm (hu_odd m)
      have hdm := hd_pos m
      have hidx : S m + 1 + (d m - 1) = S (m + 1) := by rw [hS_succ]; omega
      rw [hidx] at hAt hEt
      have hodd_pow : (3 ^ (d m - 1)) % 2 = 1 := by
        induction (d m - 1) with
        | zero => rfl
        | succ r ihr => rw [Nat.pow_succ]; omega
      have hodd_x : (aSeq (S (m + 1)) - 1) % 2 = 1 := by
        rw [hAt, Nat.mul_mod, hodd_pow, hu_odd m]
      have hge8 := aSeq_ge_8 (S (m + 1))
      have heven_next : aSeq (S (m + 1)) % 2 = 0 := by omega
      have hEnext : evCnt (S (m + 1)) = m + 1 := by
        rw [hEt, evCnt, evBit, if_pos heven_m, hEm]
      have hx_next : aSeq (S (m + 1) + 1) - 1 = 2 ^ (d (m + 1) - 1) * u (m + 1) := by
        have hx := aSeq_x_step (S (m + 1))
        rw [if_pos heven_next, hAt] at hx
        have h3eq : 3 * (3 ^ (d m - 1) * u m) + 1 = 3 ^ (d m) * u m + 1 := by
          have hp := Nat.pow_succ 3 (d m - 1)
          rw [show (d m - 1).succ = d m by omega] at hp
          calc 3 * (3 ^ (d m - 1) * u m) + 1 = (3 ^ (d m - 1) * 3) * u m + 1 := by ac_rfl
            _ = 3 ^ d m * u m + 1 := by rw [← hp]
        rw [h3eq, ← hsyr m] at hx
        have hdm1 := hd_pos (m + 1)
        have h2eq : 2 ^ d (m + 1) * u (m + 1) = 2 * (2 ^ (d (m + 1) - 1) * u (m + 1)) := by
          have hp := Nat.pow_succ 2 (d (m + 1) - 1)
          rw [show (d (m + 1) - 1).succ = d (m + 1) by omega] at hp
          rw [hp]; ac_rfl
        omega
      exact ⟨heven_next, hx_next, hEnext⟩
  have hs : ∀ (j m q r c : Nat),
      aSeq m = 2 ^ j * q + r → 3 * evCnt m = m + 4 + c → 0 < (st j r c).2 →
      aSeq (m + j) = 3 ^ j * q + (st j r c).1 ∧
      3 * evCnt (m + j) = m + j + 4 + (st j r c).2 ∧
      ∀ i ≤ j, m + i + 5 ≤ 3 * evCnt (m + i) := by
    intro j
    induction j with
    | zero =>
      intro m q r c h1 h2 h3
      simp [st] at h3 ⊢
      exact ⟨by simpa using h1, h2, by omega⟩
    | succ j ih =>
      intro m q r c h1 h2 h3
      cases c with
      | zero => simp [st] at h3
      | succ c =>
        have ep : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by rw [Nat.pow_succ]; ac_rfl
        have hpar : aSeq m % 2 = r % 2 := by rw [h1, ep]; omega
        obtain ⟨hA, hB, hC⟩ := ih (m + 1) (3 * q) (3 * r / 2) _
          (by dsimp [aSeq]; rw [h1, ep, show 2 ^ j * (3 * q) = 3 * (2 ^ j * q) by ac_rfl]; omega)
          (by rw [evCnt, evBit, hpar]; split <;> omega) h3
        rw [Nat.add_succ, ← Nat.succ_add]
        exact ⟨by rw [hA, st, Nat.pow_succ, show 3 ^ j * 3 * q = 3 ^ j * (3 * q) by ac_rfl],
          hB, fun i hi => by
            cases i with
            | zero => simp; omega
            | succ i =>
              have h := hC i (by omega)
              rw [show m + 1 + i = m + (i + 1) by omega] at h
              omega⟩
  have hg : ∀ (m t c : Nat),
      3 * evCnt t = t + 4 + c → 0 < go (2 ^ 250) (3 ^ 250) m (aSeq t) c →
      3 * evCnt (t + m * 250) = t + m * 250 + 4 + go (2 ^ 250) (3 ^ 250) m (aSeq t) c ∧
      ∀ i ≤ m * 250, t + i + 5 ≤ 3 * evCnt (t + i) := by
    intro m
    induction m with
    | zero =>
      intro t c hc hp
      simp [go] at hp ⊢
      exact ⟨hc, by omega⟩
    | succ m ih =>
      intro t c hc hp
      cases c with
      | zero => simp [go] at hp
      | succ c =>
        rw [go] at hp
        obtain ⟨hA, hB, h1⟩ := hs 250 t (aSeq t / 2 ^ 250) (aSeq t % 2 ^ 250) (c + 1)
          (Nat.div_add_mod _ _).symm hc
          (Nat.pos_of_ne_zero fun h => by rw [h] at hp; cases m <;> simp [go] at hp)
        rw [← hA] at hp
        obtain ⟨hEnd, hAll⟩ := ih (t + 250) _ hB hp
        refine ⟨?_, ?_⟩
        · have heq : t + 250 + m * 250 = t + (m + 1) * 250 := by omega
          rw [heq] at hEnd
          rw [go, ← hA]
          exact hEnd
        · intro i hi
          exact if h : i ≤ 250 then h1 i h else by
            simpa [show t + 250 + (i - 250) = t + i by omega] using hAll (i - 250) (by omega)
  have hgo_big : 99996 < go (2 ^ 250) (3 ^ 250) 800 (aSeq 3) 2 := by decide +kernel
  have ha3 : 3 * evCnt 3 = 3 + 4 + 2 := by decide
  obtain ⟨hEnd, hAll⟩ := hg 800 3 2 ha3 (by omega)
  have hSk_le : S k ≤ 200003 := by
    by_cases h : S k ≤ 200003
    · exact h
    · have hmono := evCnt_mono (show 3 + 800 * 250 ≤ S k by omega)
      have hEk := (hinv k).2.2
      omega
  have hSk_ge3 : 3 ≤ S k := by
    by_cases h : 3 ≤ S k
    · exact h
    · have hmono := evCnt_mono (show S k ≤ 2 by omega)
      have hE2 : evCnt 2 = 2 := by decide
      have hEk := (hinv k).2.2
      omega
  have hres := hAll (S k - 3) (by omega)
  rw [show 3 + (S k - 3) = S k by omega, (hinv k).2.2] at hres
  exact hres
