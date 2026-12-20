import OMAReductions.R_oeis_a239884_R1

-- Step oeis-a239884.R1.H1: hypothesis H1 of reduction oeis-a239884.R1
-- Credit: @shanyao114

private def noDiv (m d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => if d * d ≤ m then m % d != 0 && noDiv m (d + 1) k else true

private def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m 2 29

private def piGo : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => piGo n (a + if isP (n + 1) then 1 else 0)

private lemma noDiv_iff (m d k : ℕ) :
    noDiv m d k = true ↔ ∀ j, d ≤ j → j < d + k → j * j ≤ m → ¬ j ∣ m := by
  induction k generalizing d with
  | zero => simp [noDiv]; intro j; omega
  | succ k ih =>
    simp only [noDiv]
    split_ifs with h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ih, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩ j hj1 hj2 hj3
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · exact h1
        · exact h2 j hlt (by omega) hj3
      · intro H
        exact ⟨H d le_rfl (by omega) h, fun j hj1 hj2 hj3 => H j (by omega) (by omega) hj3⟩
    · simp only [true_iff]
      intro j hj1 _ hj3
      exact absurd ((Nat.mul_le_mul hj1 hj1).trans hj3) h

private lemma isP_iff (m : ℕ) (hm : m ≤ 960) : isP m = true ↔ m.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, noDiv_iff]
  constructor
  · rintro ⟨hm2, h⟩
    by_contra hnp
    have hsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 31 := by
      by_contra hge
      have h1 : 31 ≤ m.minFac := by omega
      have h2 := Nat.mul_le_mul h1 h1
      omega
    exact h m.minFac (Nat.minFac_prime (by omega)).two_le hlt hsq (Nat.minFac_dvd m)
  · intro hp
    refine ⟨hp.two_le, fun j hj2 _ hjsq hjd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd j hjd with rfl | rfl
    · omega
    · have := Nat.mul_le_mul_right j hj2
      omega

private lemma piGo_eq (n a : ℕ) (hn : n ≤ 960) : piGo n a = a + Nat.primeCounting n := by
  induction n generalizing a with
  | zero => simp [piGo]
  | succ n ih =>
    rw [piGo, ih _ (by omega)]
    dsimp [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_succ Nat.Prime (n + 1)]
    have h := isP_iff (n + 1) hn
    by_cases hp : (n + 1).Prime
    · simp [h.2 hp, hp]; omega
    · simp [show isP (n + 1) = false by cases hb : isP (n + 1) <;> simp_all, hp]

private def ivs : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (3, 4, 1), (17, 30, 2), (83, 108, 3), (241, 276, 4), (509, 546, 5), (896, 910, 6)]

private lemma hiv :
    ∀ t ∈ ivs, t.2.1 ≤ 910 ∧
      piGo (piGo t.1 0) 0 = t.2.2 * t.2.2 ∧ piGo (piGo t.2.1 0) 0 = t.2.2 * t.2.2 := by
  decide +kernel

private lemma hcov :
    ∀ n : Fin 71, 1 ≤ n.1 →
      ∃ k : Fin 71, 1 ≤ k.1 ∧ k.1 ≤ n.1 ∧ ∃ t ∈ ivs, t.1 ≤ k.1 * n.1 ∧ k.1 * n.1 ≤ t.2.1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hn h1
  obtain ⟨k, hk1, hkn, ⟨a, b, s⟩, ht, hax, hxb⟩ := hcov ⟨n, by omega⟩ h1
  obtain ⟨hb9, ha, hb⟩ := hiv (a, b, s) ht
  dsimp only at hkn hax hxb hb9 ha hb
  have hpi : ∀ m ≤ 910, piGo (piGo m 0) 0 = Nat.primeCounting (Nat.primeCounting m) := fun m hm => by
    have h1 : piGo m 0 = Nat.primeCounting m := by simpa using piGo_eq m 0 (by omega)
    have h2 : Nat.primeCounting m ≤ m + 1 := Nat.count_le Nat.Prime
    rw [h1]
    simpa using piGo_eq (Nat.primeCounting m) 0 (by omega)
  have hle1 : Nat.primeCounting (Nat.primeCounting a) ≤ Nat.primeCounting (Nat.primeCounting (k.1 * n)) :=
    Nat.monotone_primeCounting (Nat.monotone_primeCounting hax)
  have hle2 : Nat.primeCounting (Nat.primeCounting (k.1 * n)) ≤ Nat.primeCounting (Nat.primeCounting b) :=
    Nat.monotone_primeCounting (Nat.monotone_primeCounting hxb)
  rw [← hpi a (by omega), ha] at hle1
  rw [← hpi b hb9, hb] at hle2
  exact ⟨k.1, hk1, hkn, s, le_antisymm hle2 hle1⟩
