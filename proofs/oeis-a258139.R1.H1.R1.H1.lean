import OMAReductions.R_oeis_a258139_R1_H1_R1
import Mathlib

/-! For each `40 < n ≤ 400`, an explicit shift `r ≤ 5` and prime `p` with `p ^ 2 < n + r` and `n + r - p ^ 2`
prime (trial division, checked by the kernel). -/

/-- `a258139_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a258139_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a258139_trial p fuel (d + 1))

theorem a258139_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a258139_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a258139_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a258139_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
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
def a258139_isPrime (p : ℕ) : Bool := 2 ≤ p && a258139_trial p p 2

theorem a258139_isPrime_iff (p : ℕ) : a258139_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a258139_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a258139_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩


/-- The check for one `n` with the witnesses `r` and `p`. -/
def a258139_ok (n r p : ℕ) : Bool :=
  decide (r ≤ 5) && a258139_isPrime p && decide (p ^ 2 < n + r) && a258139_isPrime (n + r - p ^ 2)

theorem a258139_ok_sound (n r p : ℕ) (h : a258139_ok n r p = true) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  simp only [a258139_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨r, p, n + r - p ^ 2, h1, (a258139_isPrime_iff p).mp h2, (a258139_isPrime_iff _).mp h4, by omega⟩

def a258139_walk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (r, p) :: t => a258139_ok n r p && a258139_walk (n + 1) t

theorem a258139_walk_sound : ∀ (T : List (ℕ × ℕ)) (lo : ℕ), a258139_walk lo T = true →
    ∀ n, lo ≤ n → n < lo + T.length →
      ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  intro T
  induction T with
  | nil => intro lo _ n h1 h2; simp at h2; omega
  | cons e t ih =>
    intro lo hw n h1 h2
    obtain ⟨r, p⟩ := e
    simp only [a258139_walk, Bool.and_eq_true] at hw
    by_cases he : n = lo
    · subst he
      exact a258139_ok_sound n r p hw.1
    · simp only [List.length_cons] at h2
      exact ih (lo + 1) hw.2 n (by omega) (by omega)

set_option maxRecDepth 100000 in
def a258139_T : List (ℕ × ℕ) := [(0, 2), (0, 5), (1, 5), (0, 5), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (0, 2), (0, 3), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (2, 7), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (1, 2), (0, 2), (0, 5), (1, 3), (0, 3), (1, 3), (0, 3), (0, 2), (0, 5), (2, 2), (1, 2), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (1, 3), (0, 3), (0, 2), (0, 5), (1, 5), (0, 5), (0, 2), (0, 3), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (2, 5), (1, 5), (0, 5), (1, 3), (0, 3), (2, 2), (1, 2), (0, 2), (0, 7), (1, 5), (0, 5), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (0, 2), (0, 3), (1, 7), (0, 7), (1, 3), (0, 3), (0, 11), (0, 11), (1, 5), (0, 5), (1, 5), (0, 5), (2, 2), (1, 2), (0, 2), (0, 5), (1, 5), (0, 5), (0, 2), (0, 3), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (1, 2), (0, 2), (0, 11), (1, 3), (0, 3), (1, 3), (0, 3), (1, 7), (0, 7), (1, 5), (0, 5), (0, 2), (1, 2), (0, 2), (0, 5), (1, 3), (0, 3), (1, 3), (0, 3), (0, 2), (0, 5), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (0, 11), (2, 2), (1, 2), (0, 2), (0, 3), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (2, 7), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (1, 2), (0, 2), (0, 7), (1, 3), (0, 3), (1, 3), (0, 3), (1, 5), (0, 5), (1, 11), (0, 11), (0, 2), (1, 2), (0, 2), (0, 5), (1, 3), (0, 3), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (1, 3), (0, 3), (1, 11), (0, 11), (1, 7), (0, 7), (2, 2), (1, 2), (0, 2), (0, 5), (1, 5), (0, 5), (1, 3), (0, 3), (1, 5), (0, 5), (1, 5), (0, 5), (2, 2), (1, 2), (0, 2), (0, 7), (1, 7), (0, 7), (0, 2), (0, 3), (0, 2), (0, 11), (1, 3), (0, 3), (0, 2), (0, 3), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (1, 2), (0, 2), (0, 7), (1, 3), (0, 3), (1, 3), (0, 3), (1, 5), (0, 5), (1, 5), (0, 5), (0, 2), (2, 5), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (2, 5), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (2, 11), (1, 11), (0, 11), (1, 3), (0, 3), (0, 2), (1, 2), (0, 2), (0, 5), (1, 3), (0, 3), (1, 3), (0, 3), (0, 2), (0, 5), (1, 11), (0, 11), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (0, 17), (0, 3), (1, 5), (0, 5), (1, 5), (0, 5), (0, 2), (2, 7), (1, 7), (0, 7), (1, 3), (0, 3), (3, 5), (2, 5), (1, 5), (0, 5), (1, 5), (0, 5), (2, 2), (1, 2), (0, 2), (0, 7), (1, 11), (0, 11), (0, 2), (0, 3), (0, 2), (0, 5), (1, 3), (0, 3), (0, 2), (0, 3), (3, 3), (2, 3), (1, 3), (0, 3), (3, 7), (2, 7), (1, 7), (0, 7), (1, 5), (0, 5), (2, 2), (1, 2), (0, 2), (0, 5), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (0, 5), (1, 11), (0, 11), (1, 3), (0, 3), (1, 11), (0, 11), (1, 11), (0, 11), (0, 2), (1, 2), (0, 2), (0, 11), (1, 3), (0, 3), (0, 2), (0, 3), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (0, 19), (1, 7), (0, 7), (1, 3), (0, 3), (2, 2), (1, 2), (0, 2), (0, 5), (1, 5), (0, 5), (1, 3), (0, 3), (0, 2), (0, 5), (1, 7), (0, 7), (1, 3), (0, 3), (0, 2), (0, 5), (1, 7), (0, 7), (0, 2), (0, 3), (1, 11), (0, 11), (1, 3), (0, 3), (0, 2), (2, 7), (1, 7), (0, 7), (1, 3), (0, 3), (2, 2), (1, 2)]

set_option maxRecDepth 100000 in
theorem a258139_T_len : a258139_T.length = 360 := rfl

theorem a258139_T_ok : a258139_walk 41 a258139_T = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a258139_R1_H1_R1.H1 := by
  intro n _ h1 h2
  exact a258139_walk_sound a258139_T 41 a258139_T_ok n (by omega) (by rw [a258139_T_len]; omega)
