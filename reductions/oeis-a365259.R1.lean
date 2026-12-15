import OMAStatements.S_oeis_a365259

-- Reduction oeis-a365259.R1 of oeis-a365259
-- Credit: @Takagi-Keen

namespace OMA.R_oeis_a365259_R1

open OMA.S_oeis_a365259 (Eligible)

private theorem earlier_multiple {a : ℕ → ℕ} {n m p e : ℕ}
    (hmin : IsLeast {k | Eligible a n k} (a n)) (hp : p.Prime)
    (hpow : a n = p^e) (hpm : p ∣ m) (hm : 0 < m) (hlt : m < a n) :
    ∃ i, 0 < i ∧ i < n ∧ a i = m := by
  by_contra! hmiss
  have he : Eligible a n (a n) := hmin.1
  have share (i : ℕ) (hg : 1 < (a i).gcd (a n)) : 1 < (a i).gcd m := by
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := (a i).gcd (a n)) (by omega)
    have hri := hd.trans (Nat.gcd_dvd_left _ _)
    have hrn := hd.trans (Nat.gcd_dvd_right _ _)
    rw [hpow] at hrn
    have her := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrn)
    have hdg := Nat.dvd_gcd hri (show r ∣ m from her ▸ hpm)
    exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm) hdg)
  have hel : Eligible a n m :=
    ⟨hm, fun i hi hin => hmiss i hi hin, share _ he.2.2.1,
      fun i hi hin hs => share i (he.2.2.2 i hi hin hs)⟩
  exact (not_le_of_gt hlt) (hmin.2 hel)

/-- Prime occurrence. Each prime occurs as a value of the greedy sequence. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 2 ∧
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) ∧
    ∀ p : ℕ, p.Prime → ∃ i, 0 < i ∧ a i = p

/-- Prime-power continuation. Once a positive power of a prime has appeared,
the next power of the same prime appears at a later position. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 → a 2 = 2 →
    (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) →
    ∀ p e i : ℕ, p.Prime → 0 < e → 0 < i → a i = p^e →
      ∃ j, i < j ∧ a j = p^(e+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365259.main := by
  rintro ⟨a, h1, h2, hmin, hpr⟩ hnext
  refine ⟨a, h1, h2, hmin, ?_⟩
  have hinj {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
    by_cases hj : 3 ≤ j
    · exact ((hmin j hj).1 : Eligible a j (a j)).2.1 i hi hij
    · have ei : i = 1 := by omega
      have ej : j = 2 := by omega
      simp [ei, ej, h1, h2]
  intro m hm
  suffices hex : ∃ i, 0 < i ∧ a i = m by
    obtain ⟨i, hi, he⟩ := hex
    refine ⟨i, ⟨hi, he⟩, fun j hj => ?_⟩
    rcases lt_trichotomy j i with h | h | h
    · exact (hinj hj.1 h (hj.2.trans he.symm)).elim
    · exact h
    · exact (hinj hi h (he.trans hj.2.symm)).elim
  by_cases hm1 : m = 1
  · exact ⟨1, by decide, hm1 ▸ h1⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hits (t : ℕ) : ∃ i, 0 < i ∧ a i = p^(t+1) := by
    induction t with
    | zero => simpa using hpr p hp
    | succ t ih =>
      obtain ⟨i, hi, he⟩ := ih
      obtain ⟨j, hj, hej⟩ := hnext a h1 h2 hmin p (t+1) i hp (by omega) hi he
      exact ⟨j, lt_trans hi hj, hej⟩
  have growth (t : ℕ) : t < p^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 0 < p^t := pow_pos hp.pos _
      have hp2 := hp.two_le
      rw [pow_succ]
      nlinarith
  obtain ⟨n, hn, he⟩ := hits m
  have hbig := growth (m+1)
  have h3 : 3 ≤ n := by
    by_contra! hlt
    have hs : n = 1 ∨ n = 2 := by omega
    rcases hs with rfl | rfl <;> simp only [h1, h2] at he <;> omega
  obtain ⟨i, hi, _, him⟩ := earlier_multiple (hmin n h3) hp he hpm hm (by omega)
  exact ⟨i, hi, him⟩

end OMA.R_oeis_a365259_R1
