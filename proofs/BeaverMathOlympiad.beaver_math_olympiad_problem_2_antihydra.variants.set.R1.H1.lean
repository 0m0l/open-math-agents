import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1

/-! Step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R1.H1. -/

def st : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, c => (r, c)
  | _ + 1, _, 0 => (0, 0)
  | k + 1, r, c + 1 => st k (3 * r / 2) (if r % 2 = 0 then c + 3 else c)

def go (p q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | _ + 1, _, 0 => 0
  | m + 1, a, c + 1 => let s := st 250 (a % p) (c + 1); go p q m (q * (a / p) + s.1) s.2

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1.H1 := by
  intro a h0 ha n hn
  let E (k : ℕ) := ((Finset.Ico 0 k).filter fun x ↦ Even (a x)).card
  let b (k : ℕ) : ℤ := 3 * (E k : ℤ) - k
  have hb : ∀ k, b (k + 1) = if a k % 2 = 0 then b k + 2 else b k - 1 := by
    intro k
    have hE : E (k + 1) = E k + if a k % 2 = 0 then 1 else 0 := by
      simp only [E, ← Finset.range_eq_Ico, Finset.range_add_one, Finset.filter_insert, Nat.even_iff]
      split_ifs <;> simp [Finset.card_insert_of_notMem]
    dsimp only [b]; rw [hE]; split_ifs <;> push_cast <;> ring
  have hs : ∀ k m q r (c : ℕ), a m = 2 ^ k * q + r → b m + 1 = c → 0 < (st k r c).2 →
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
  have hg : ∀ m t (c : ℕ), b t + 1 = c → 0 < go (2 ^ 250) (3 ^ 250) m (a t) c → ∀ i ≤ m * 250, 0 ≤ b (t + i) := by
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
  have hbn : 0 ≤ b n := by simpa using hg 400 0 1 (by simp [b, E]) (by rw [h0]; decide +kernel) n (by omega)
  have hsum : E n + ((Finset.Ico 0 n).filter fun x ↦ Odd (a x)).card = n := by
    simpa [E, Nat.not_even_iff_odd] using
      Finset.card_filter_add_card_filter_not (s := Finset.Ico 0 n) (fun x ↦ Even (a x))
  dsimp only [b, E] at hbn hsum; omega
