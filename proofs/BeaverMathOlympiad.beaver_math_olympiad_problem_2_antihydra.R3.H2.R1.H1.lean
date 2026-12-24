import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1

-- Credit: @jaltez

private def T (x : Nat) : Nat := (3 * x + x % 2) / 2

private def xSeq : Nat → Nat
  | 0 => 11
  | n + 1 => T (xSeq n)

private def oddCnt : Nat → Nat
  | 0 => 0
  | n + 1 => oddCnt n + xSeq n % 2

private def st : Nat → Nat → Nat → Nat × Nat
  | 0, r, c => (r, c)
  | _ + 1, _, 0 => (0, 0)
  | k + 1, r, c + 1 => st k (T r) (c + 3 * (r % 2))

private def go (p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | _ + 1, _, 0 => 0
  | m + 1, x, c + 1 => let s := st 250 (x % p) (c + 1); go p q m (q * (x / p) + s.1) s.2

private theorem oddCnt_mono : ∀ {m n : Nat}, m ≤ n → oddCnt m ≤ oddCnt n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem pow3_odd : ∀ n : Nat, 3 ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, Nat.mul_mod, pow3_odd n]

private theorem pow_pred (b : Nat) {n : Nat} (h : 1 ≤ n) : b * b ^ (n - 1) = b ^ n := by
  rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega

theorem OMA.solution :
    OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1.H1 := by
  intro d u hd0 hu0 hd_pos hu_odd hsyr k hk3 hk100
  let S (m : Nat) : Nat := ((List.range m).map d).sum
  have hS : ∀ m, S (m + 1) = S m + d m := fun m => by
    simp [S, List.range_succ]
  have hinv : ∀ m, xSeq (S m) = 2 ^ (d m - 1) * u m ∧ oddCnt (S m) = m := by
    intro m
    induction m with
    | zero => simp [S, xSeq, oddCnt, hd0, hu0]
    | succ m ih =>
      have hrun : ∀ t, t ≤ d m - 1 →
          xSeq (S m + t) = 2 ^ (d m - 1 - t) * (3 ^ t * u m) ∧ oddCnt (S m + t) = m := by
        intro t
        induction t with
        | zero => intro _; simpa using ih
        | succ t iht =>
          intro ht
          obtain ⟨hx, ho⟩ := iht (by omega)
          have he : 2 ^ (d m - 1 - t) = 2 * 2 ^ (d m - 1 - (t + 1)) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
          have hx' : xSeq (S m + t) = 2 * (2 ^ (d m - 1 - (t + 1)) * (3 ^ t * u m)) := by
            rw [hx, he, Nat.mul_assoc]
          have hev : xSeq (S m + t) % 2 = 0 := by rw [hx']; omega
          refine ⟨?_, by rw [← Nat.add_assoc, oddCnt, ho, hev, Nat.add_zero]⟩
          rw [← Nat.add_assoc, xSeq, T, hev, hx', Nat.add_zero]
          have hdiv : 3 * (2 * (2 ^ (d m - 1 - (t + 1)) * (3 ^ t * u m))) / 2 =
              3 * (2 ^ (d m - 1 - (t + 1)) * (3 ^ t * u m)) := by omega
          rw [hdiv, Nat.pow_succ]
          ac_rfl
      obtain ⟨hx, ho⟩ := hrun (d m - 1) (Nat.le_refl _)
      rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hx
      have hodd : xSeq (S m + (d m - 1)) % 2 = 1 := by
        rw [hx, Nat.mul_mod, pow3_odd, hu_odd]
      have hstep : S (m + 1) = S m + (d m - 1) + 1 := by rw [hS]; have := hd_pos m; omega
      rw [hstep, xSeq, oddCnt, ho, hodd, T, hodd, hx]
      refine ⟨?_, rfl⟩
      have h3 : 3 * (3 ^ (d m - 1) * u m) + 1 = 3 ^ d m * u m + 1 := by
        rw [← Nat.mul_assoc, pow_pred 3 (hd_pos m)]
      have h2 : 2 ^ d (m + 1) * u (m + 1) = 2 * (2 ^ (d (m + 1) - 1) * u (m + 1)) := by
        rw [← Nat.mul_assoc, pow_pred 2 (hd_pos (m + 1))]
      rw [h3, ← hsyr m, h2]
      omega
  have hs : ∀ j m q r c,
      xSeq m = 2 ^ j * q + r → 3 * oddCnt m = m + 4 + c → 0 < (st j r c).2 →
      xSeq (m + j) = 3 ^ j * q + (st j r c).1 ∧
      3 * oddCnt (m + j) = m + j + 4 + (st j r c).2 ∧
      ∀ i ≤ j, m + i + 5 ≤ 3 * oddCnt (m + i) := by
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
        have h2j : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by rw [Nat.pow_succ]; ac_rfl
        have hpar : xSeq m % 2 = r % 2 := by rw [h1, h2j]; omega
        obtain ⟨hA, hB, hC⟩ := ih (m + 1) (3 * q) (T r) (c + 3 * (r % 2))
          (by dsimp [xSeq, T]; rw [hpar, h1, h2j, show 2 ^ j * (3 * q) = 3 * (2 ^ j * q) by ac_rfl]; omega)
          (by rw [oddCnt, hpar]; omega) h3
        rw [Nat.add_succ, ← Nat.succ_add]
        exact ⟨by rw [hA, st, Nat.pow_succ, Nat.mul_assoc],
          hB, fun i hi => by
            cases i with
            | zero => simp; omega
            | succ i =>
              have := hC i (by omega)
              rw [show m + 1 + i = m + (i + 1) by omega] at this
              exact this⟩
  have hg : ∀ m t c,
      3 * oddCnt t = t + 4 + c → 0 < go (2 ^ 250) (3 ^ 250) m (xSeq t) c →
      3 * oddCnt (t + m * 250) = t + m * 250 + 4 + go (2 ^ 250) (3 ^ 250) m (xSeq t) c ∧
      ∀ i ≤ m * 250, t + i + 5 ≤ 3 * oddCnt (t + i) := by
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
        obtain ⟨hA, hB, h1⟩ := hs 250 t (xSeq t / 2 ^ 250) (xSeq t % 2 ^ 250) (c + 1)
          (Nat.div_add_mod _ _).symm hc
          (Nat.pos_of_ne_zero fun h => by rw [h] at hp; cases m <;> simp [go] at hp)
        rw [← hA] at hp
        obtain ⟨hEnd, hAll⟩ := ih (t + 250) _ hB hp
        refine ⟨?_, ?_⟩
        · rw [show t + (m + 1) * 250 = t + 250 + m * 250 by omega, hEnd, go, ← hA]
        · intro i hi
          exact if h : i ≤ 250 then h1 i h else by
            simpa [show t + 250 + (i - 250) = t + i by omega] using hAll (i - 250) (by omega)
  have hgo : 99994 < go (2 ^ 250) (3 ^ 250) 800 (xSeq 4) 1 := by decide +kernel
  obtain ⟨hEnd, hAll⟩ := hg 800 4 1 (by decide) (by omega)
  have hEk := (hinv k).2
  have hle : S k ≤ 200004 := by
    by_cases h : S k ≤ 200004
    · exact h
    · have := oddCnt_mono (show 4 + 800 * 250 ≤ S k by omega); omega
  have hge : 4 ≤ S k := by
    by_cases h : 4 ≤ S k
    · exact h
    · have := oddCnt_mono (show S k ≤ 3 by omega)
      have : oddCnt 3 = 2 := by decide
      omega
  have hres := hAll (S k - 4) (by omega)
  rw [show 4 + (S k - 4) = S k by omega, hEk] at hres
  exact hres
