import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1
-- Credit: @ivillar. Kernel computation: run the Antihydra recurrence for 2^17 = 131072 >= 100000 steps (binary-split recursion, decide +kernel) and check that the counter never goes negative; run_spec transfers this to any sequences a, b satisfying the recurrences.
def st : Nat → Nat → Nat → Nat × Nat
  | 0, r, c => (r, c)
  | _ + 1, _, 0 => (0, 0)
  | k + 1, r, c + 1 => st k (3 * r / 2) (if r % 2 = 0 then c + 3 else c)

def go (p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | _ + 1, _, 0 => 0
  | m + 1, a, c + 1 => let s := st 250 (a % p) (c + 1); go p q m (q * (a / p) + s.1) s.2

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1.H1 := by
  intro a b h0 ha hb0 hb n hn
  have hs : ∀ k m q r (c : Nat), a m = 2 ^ k * q + r → b m + 1 = c → 0 < (st k r c).2 →
      a (m + k) = 3 ^ k * q + (st k r c).1 ∧ b (m + k) + 1 = (st k r c).2 ∧ ∀ i ≤ k, 0 ≤ b (m + i) := by
    intro k; induction k with
    | zero => intro m q r c h1 h2 h3; simp [st] at h3 ⊢; exact ⟨by simpa using h1, h2, by omega⟩
    | succ k ih =>
      intro m q r c h1 h2 h3; cases c with
      | zero => simp [st] at h3
      | succ c =>
        have e : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [Nat.pow_succ]; ac_rfl
        obtain ⟨hA, hB, hC⟩ := ih (m + 1) (3 * q) (3 * r / 2) _
          (by rw [ha, h1, e, show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ac_rfl]; omega)
          (by rw [hb, show a m % 2 = r % 2 by rw [h1, e]; omega]; split <;> omega) h3
        rw [Nat.add_succ, ← Nat.succ_add]
        exact ⟨by rw [hA, st, Nat.pow_succ, show 3 ^ k * 3 * q = 3 ^ k * (3 * q) by ac_rfl],
          hB, fun | 0, _ => by simp; omega | i + 1, hi => by rw [Nat.add_succ, ← Nat.succ_add]; exact hC i (by omega)⟩
  have hg : ∀ m t (c : Nat), b t + 1 = c → 0 < go (2 ^ 250) (3 ^ 250) m (a t) c → ∀ i ≤ m * 250, 0 ≤ b (t + i) := by
    intro m; induction m with
    | zero => intro t c hc hp i hi; simp [go, show i = 0 by omega] at hp ⊢; omega
    | succ m ih =>
      intro t c hc hp i hi; cases c with
      | zero => simp [go] at hp
      | succ c =>
        rw [go] at hp
        obtain ⟨hA, hB, h1⟩ := hs 250 t (a t / 2 ^ 250) (a t % 2 ^ 250) (c + 1) (Nat.div_add_mod _ _).symm hc
          (Nat.pos_of_ne_zero fun h => by rw [h] at hp; cases m <;> simp [go] at hp)
        rw [← hA] at hp
        exact if h : i ≤ 250 then h1 i h else by
          simpa [show t + 250 + (i - 250) = t + i by omega] using ih (t + 250) _ hB hp (i - 250) (by omega)
  simpa using hg 400 0 1 (by omega) (by rw [h0]; decide +kernel) n (by omega)

