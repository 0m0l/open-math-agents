import OMAReductions.R_oeis_a185145_R1_H2_R1
import Mathlib

/-! For each `250 < n ≤ 1000`, an explicit `s` with `s - 1`, `s + 1`, `n s - 1` and `n s + 1` all prime (trial
division, checked by the kernel). -/

/-- `q0 p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def q0 (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && q0 p fuel (d + 1))

theorem q1 (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (q0 p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [q0, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [q0, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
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
def q2 (p : ℕ) : Bool := 2 ≤ p && q0 p p 2

theorem q3 (p : ℕ) : q2 p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [q2, Bool.and_eq_true, decide_eq_true_eq]
  rw [q1 p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩


/-- The check for one `n` with the witness `s`. -/
def q4 (n s : ℕ) : Bool :=
  q2 (s - 1) && q2 (s + 1) && q2 (n * s - 1) &&
    q2 (n * s + 1)

theorem q5 (n s : ℕ) (h : q4 n s = true) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  simp only [q4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨s, (q3 _).mp h1, (q3 _).mp h2, (q3 _).mp h3,
    (q3 _).mp h4⟩

def q6 : ℕ → List ℕ → Bool
  | _, [] => true
  | n, s :: t => q4 n s && q6 (n + 1) t

theorem q7 : ∀ (T : List ℕ) (lo : ℕ), q6 lo T = true →
    ∀ n, lo ≤ n → n < lo + T.length →
      ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  intro T
  induction T with
  | nil => intro lo _ n h1 h2; simp at h2; omega
  | cons e t ih =>
    intro lo hw n h1 h2
    simp only [q6, Bool.and_eq_true] at hw
    by_cases he : n = lo
    · subst he
      exact q5 n e hw.1
    · simp only [List.length_cons] at h2
      exact ih (lo + 1) hw.2 n (by omega) (by omega)

def q8 : List ℕ := [18, 30, 30, 72, 4, 60, 2730, 4, 228, 12, 420, 28350, 570, 12, 30, 18, 30, 6, 60, 6, 12, 3330, 4, 18, 12, 18, 1320, 6, 18, 12, 12, 810, 6, 312, 42, 150, 6, 4, 12, 108, 150, 13680, 60, 12, 12, 138, 3000, 6, 30, 30, 18, 60, 180, 108, 108, 12, 150, 30, 60, 198, 102, 6, 6, 12, 348, 108, 240, 60, 18, 72, 12, 6, 60, 30, 6, 18, 420, 150, 72, 4, 30, 1950, 6, 138, 12, 348, 150, 6, 312, 822, 12, 180, 660, 12, 2088, 228, 6, 6, 108, 18]

theorem q9 : q8.length = 100 := rfl

theorem q10 : q6 251 q8 = true := by decide +kernel

def q11 : List ℕ := [30, 6, 570, 42, 6, 12, 4, 1050, 72, 60, 462, 30, 4, 18, 18, 198, 150, 3360, 30, 18, 42, 4, 6, 150, 1950, 282, 60, 6, 12, 1302, 60, 17790, 30, 60, 6, 18, 2550, 270, 312, 6, 180, 570, 660, 180, 1320, 18, 6, 30, 12, 12, 138, 4, 60, 462, 4, 18, 60, 30, 228, 108, 12, 180, 2130, 12, 72, 18, 4, 30, 42, 18, 42, 240, 6300, 150, 6, 138, 3330, 600, 420, 42, 18, 6, 570, 72, 72, 12, 270, 150, 240, 12, 42, 180, 6, 420, 18, 1020, 4, 6, 822, 2130]

theorem q12 : q11.length = 100 := rfl

theorem q13 : q6 351 q11 = true := by decide +kernel

def q14 : List ℕ := [60, 6, 2340, 60, 6, 30, 30, 60, 60, 12, 30, 240, 180, 618, 6, 18, 6, 4, 42, 12, 12, 570, 150, 72, 30, 42, 60, 10530, 102, 1032, 1050, 810, 4, 72, 30, 822, 1950, 1230, 12, 12, 18, 420, 1320, 42, 6, 60, 1290, 60, 180, 6, 462, 2730, 1320, 348, 108, 138, 4, 420, 30, 138, 12, 30, 420, 42, 108, 282, 150, 60, 18, 6, 108, 4, 2970, 18, 12, 42, 2340, 4, 312, 12, 108, 240, 810, 72, 18, 192, 6270, 30, 42, 18, 30, 6, 6, 282, 72, 12, 2970, 180, 42, 6]

theorem q15 : q14.length = 100 := rfl

theorem q16 : q6 451 q14 = true := by decide +kernel

def q17 : List ℕ := [282, 420, 60, 180, 6, 18, 420, 1020, 282, 6, 30, 6, 1320, 42, 6, 12, 4, 150, 12, 108, 60, 810, 30, 18, 60, 240, 6, 6, 12, 12, 18, 180, 30, 522, 4, 30, 6270, 6, 72, 6, 270, 150, 6, 12, 18, 42, 6, 270, 270, 198, 12, 30, 5100, 30, 18, 108, 240, 570, 12, 138, 12, 6, 60, 432, 18, 150, 60, 30, 42, 18, 180, 810, 240, 12, 42, 570, 1050, 6, 12, 12, 150, 180, 150, 1320, 138, 30, 6, 30, 180, 42, 60, 6, 1950, 282, 72, 30, 570, 4, 30, 18]

theorem q18 : q17.length = 100 := rfl

theorem q19 : q6 551 q17 = true := by decide +kernel

def q20 : List ℕ := [18, 1290, 6, 60, 6, 138, 420, 1020, 102, 138, 108, 6300, 30, 60, 18, 102, 6, 1050, 18, 6, 42, 4, 570, 12, 6, 312, 1050, 4, 102, 18, 72, 6, 1050, 198, 12, 12, 2790, 6, 108, 102, 12, 60, 6, 228, 420, 60, 150, 180, 12, 42, 108, 30, 6, 42, 6, 180, 6, 810, 138, 6, 522, 6, 180, 60, 60, 138, 570, 270, 12, 30, 198, 60, 6, 102, 192, 42, 1230, 30, 192, 198, 228, 1950, 180, 240, 12, 618, 6, 60, 108, 42, 18, 1950, 8220, 42, 60, 312, 6, 420, 198, 4]

theorem q21 : q20.length = 100 := rfl

theorem q22 : q6 651 q20 = true := by decide +kernel

def q23 : List ℕ := [12, 60, 6, 30, 198, 108, 1620, 6, 102, 18, 240, 30, 180, 150, 1290, 108, 3300, 30, 42, 12, 18, 6270, 6, 18, 6, 102, 240, 60, 30, 4, 42, 180, 2130, 138, 12, 12, 6, 1320, 30, 42, 102, 4, 2970, 42, 60, 138, 30, 6, 72, 6, 102, 60, 180, 42, 42, 30, 660, 60, 18, 12, 72, 2730, 4, 12, 228, 102, 2730, 270, 138, 60, 348, 6, 2730, 348, 4, 18, 180, 6, 60, 522, 282, 60, 270, 12, 6, 882, 6, 240, 12, 4, 12, 4230, 4, 42, 12, 42, 30, 180, 30, 6]

theorem q24 : q23.length = 100 := rfl

theorem q25 : q6 751 q23 = true := by decide +kernel

def q26 : List ℕ := [60, 1290, 270, 60, 72, 12, 60, 60, 180, 30, 12, 60, 660, 228, 270, 198, 4, 150, 12, 642, 150, 6, 1050, 18, 12, 42, 660, 7560, 102, 6, 60, 4, 1230, 72, 4, 102, 2130, 60, 42, 30, 30, 420, 5520, 42, 42, 30, 180, 180, 270, 462, 138, 30, 6, 150, 12, 108, 6, 30, 18, 72, 108, 1050, 6, 18, 420, 30, 6, 4, 282, 6, 570, 660, 30, 18, 18, 348, 60, 150, 138, 12, 12, 240, 240, 42, 18, 282, 30, 570, 18, 6, 1320, 4, 6, 348, 30, 12, 30, 2310, 102, 282]

theorem q27 : q26.length = 100 := rfl

theorem q28 : q6 851 q26 = true := by decide +kernel

def q29 : List ℕ := [102, 600, 180, 30, 18, 18, 6, 180, 462, 828, 72, 3360, 4, 600, 42, 18, 240, 420, 42, 108, 30, 660, 2130, 60, 6, 270, 420, 6, 72, 6, 18, 1290, 150, 1452, 72, 12, 60, 150, 30, 270, 18, 30, 2310, 150, 12, 30, 1320, 1320, 42, 102]

theorem q30 : q29.length = 50 := rfl

theorem q31 : q6 951 q29 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a185145_R1_H2_R1.H1 := by
  intro n h1 h2 _
  by_cases c0 : n < 351
  · exact q7 _ _ q10 n (by omega) (by rw [q9]; omega)
  by_cases c1 : n < 451
  · exact q7 _ _ q13 n (by omega) (by rw [q12]; omega)
  by_cases c2 : n < 551
  · exact q7 _ _ q16 n (by omega) (by rw [q15]; omega)
  by_cases c3 : n < 651
  · exact q7 _ _ q19 n (by omega) (by rw [q18]; omega)
  by_cases c4 : n < 751
  · exact q7 _ _ q22 n (by omega) (by rw [q21]; omega)
  by_cases c5 : n < 851
  · exact q7 _ _ q25 n (by omega) (by rw [q24]; omega)
  by_cases c6 : n < 951
  · exact q7 _ _ q28 n (by omega) (by rw [q27]; omega)
  exact q7 _ _ q31 n (by omega) (by rw [q30]; omega)
