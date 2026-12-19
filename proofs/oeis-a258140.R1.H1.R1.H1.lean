import OMAReductions.R_oeis_a258140_R1_H1_R1
import Mathlib

/-! For each `40 < n ≤ 400` off the exceptional set, an explicit prime `p` with `p ^ 2 < 6 n + 2` and
`6 n + 2 - p ^ 2` prime (trial division, checked by the kernel). -/

/-- `a258140_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a258140_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a258140_trial p fuel (d + 1))

theorem a258140_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a258140_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a258140_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a258140_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test by trial division, agreeing with `Nat.Prime`. -/
def a258140_isPrime (p : ℕ) : Bool := 2 ≤ p && a258140_trial p p 2

theorem a258140_isPrime_iff (p : ℕ) : a258140_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a258140_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a258140_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩


/-- The check for one `n` with the witness `p`. -/
def a258140_ok (n p : ℕ) : Bool :=
  decide (n ∈ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) ||
    (a258140_isPrime p && decide (p ^ 2 < 6 * n + 2) && a258140_isPrime (6 * n + 2 - p ^ 2))

theorem a258140_ok_sound (n p : ℕ) (h : a258140_ok n p = true)
    (hn : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  simp only [a258140_ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd h hn
  · exact ⟨p, 6 * n + 2 - p ^ 2, (a258140_isPrime_iff p).mp h1, (a258140_isPrime_iff _).mp h3, by omega⟩

def a258140_walk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: t => a258140_ok n p && a258140_walk (n + 1) t

theorem a258140_walk_sound : ∀ (T : List ℕ) (lo : ℕ), a258140_walk lo T = true →
    ∀ n, lo ≤ n → n < lo + T.length → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  intro T
  induction T with
  | nil => intro lo _ n h1 h2; simp at h2; omega
  | cons e t ih =>
    intro lo hw n h1 h2 hn
    simp only [a258140_walk, Bool.and_eq_true] at hw
    by_cases he : n = lo
    · subst he
      exact a258140_ok_sound n e hw.1 hn
    · simp only [List.length_cons] at h2
      exact ih (lo + 1) hw.2 n (by omega) (by omega) hn

set_option maxRecDepth 100000 in
def a258140_T : List ℕ := [3, 5, 3, 3, 3, 3, 11, 3, 5, 3, 5, 11, 3, 3, 5, 5, 11, 11, 3, 3, 3, 5, 7, 7, 3, 3, 5, 3, 7, 5, 3, 5, 3, 5, 3, 3, 5, 3, 3, 5, 3, 11, 3, 7, 3, 3, 5, 3, 7, 11, 5, 11, 11, 3, 3, 3, 11, 7, 3, 3, 3, 0, 7, 3, 5, 5, 5, 3, 3, 3, 3, 19, 7, 3, 3, 5, 0, 3, 5, 7, 3, 5, 7, 13, 3, 5, 5, 3, 5, 3, 7, 5, 7, 3, 5, 3, 19, 3, 3, 13, 3, 5, 7, 3, 3, 5, 5, 3, 3, 5, 5, 29, 3, 7, 5, 3, 5, 3, 3, 3, 7, 11, 3, 3, 3, 11, 11, 0, 5, 3, 3, 5, 3, 5, 13, 3, 5, 3, 5, 7, 5, 5, 3, 3, 3, 3, 29, 11, 7, 5, 5, 5, 3, 7, 3, 5, 11, 3, 3, 3, 11, 11, 7, 3, 3, 3, 11, 7, 5, 5, 3, 5, 7, 3, 3, 3, 5, 3, 3, 5, 3, 11, 7, 5, 5, 11, 29, 3, 3, 3, 23, 19, 11, 5, 11, 3, 5, 7, 3, 3, 3, 5, 3, 13, 5, 5, 5, 3, 3, 3, 3, 5, 3, 17, 3, 7, 11, 11, 5, 3, 3, 5, 3, 17, 3, 7, 5, 3, 3, 3, 3, 5, 13, 3, 5, 7, 11, 7, 3, 5, 5, 5, 11, 3, 7, 3, 5, 3, 13, 3, 5, 41, 17, 5, 5, 5, 5, 7, 3, 5, 5, 5, 3, 5, 3, 7, 11, 7, 3, 11, 11, 11, 3, 3, 5, 3, 5, 3, 3, 3, 7, 29, 3, 13, 11, 3, 29, 13, 5, 3, 3, 11, 7, 3, 3, 5, 5, 13, 3, 5, 3, 5, 7, 7, 3, 3, 19, 3, 3, 7, 3, 5, 3, 23, 7, 3, 19, 3, 5, 3, 5, 11, 7, 5, 7, 13, 5, 7, 3, 3, 5, 11, 17, 3, 3, 11, 5, 7, 3, 3, 7, 5, 7, 3, 5, 3, 11, 7, 5, 3, 3, 19, 3, 3, 5, 17, 29, 3, 5, 3]

set_option maxRecDepth 100000 in
theorem a258140_T_len : a258140_T.length = 360 := rfl

theorem a258140_T_ok : a258140_walk 41 a258140_T = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258140_R1_H1_R1.H1 := by
  intro n hn h1 h2
  exact a258140_walk_sound a258140_T 41 a258140_T_ok n (by omega) (by rw [a258140_T_len]; omega) hn
