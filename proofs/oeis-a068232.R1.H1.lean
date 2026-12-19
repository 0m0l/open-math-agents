import OMAReductions.R_oeis_a068232_R1
import Mathlib

/-! Five consecutive primes `586153, 586189, 586213, 586237, 586273`, all `≡ 1 (mod 12)`. Each is prime and
every number strictly between two neighbours is composite (trial division), so with `i = Nat.count Nat.Prime 586153`
the primes `Nat.nth Nat.Prime (i + j)`, `j < 5`, are exactly this run; it serves every `n ≤ 5`. -/

/-- `a068232_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a068232_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a068232_trial p fuel (d + 1))

theorem a068232_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a068232_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a068232_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a068232_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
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
def a068232_isPrime (p : ℕ) : Bool := 2 ≤ p && a068232_trial p p 2

theorem a068232_isPrime_iff (p : ℕ) : a068232_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a068232_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a068232_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩


/-- Over a gap with no prime after the prime `p`, the prime count goes up by one. -/
theorem a068232_count_gap (p : ℕ) (hp : p.Prime) : ∀ g : ℕ, 0 < g → (∀ k, 0 < k → k < g → ¬ (p + k).Prime) →
    Nat.count Nat.Prime (p + g) = Nat.count Nat.Prime p + 1 := by
  intro g
  induction g with
  | zero => intro h; omega
  | succ g ih =>
    intro _ hgap
    rw [← Nat.add_assoc, Nat.count_succ]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [hp]
    · rw [ih hg (fun k hk1 hk2 => hgap k hk1 (by omega)), if_neg (hgap g hg (by omega))]

/-- No prime among `p + 1, …, p + g - 1`. -/
def a068232_gapOk (p g : ℕ) : Bool := (List.range g).all (fun k => k == 0 || !a068232_isPrime (p + k))

theorem a068232_gap_sound (p g : ℕ) (h : a068232_gapOk p g = true) :
    ∀ k, 0 < k → k < g → ¬ (p + k).Prime := by
  intro k hk1 hk2 hpk
  simp only [a068232_gapOk, List.all_eq_true, List.mem_range] at h
  have h1 := h k hk2
  rw [(a068232_isPrime_iff _).mpr hpk, Bool.not_true, Bool.or_false, beq_iff_eq] at h1
  omega

theorem a068232_p0 : (586153 : ℕ).Prime := (a068232_isPrime_iff _).mp (by decide +kernel)
theorem a068232_p1 : (586189 : ℕ).Prime := (a068232_isPrime_iff _).mp (by decide +kernel)
theorem a068232_p2 : (586213 : ℕ).Prime := (a068232_isPrime_iff _).mp (by decide +kernel)
theorem a068232_p3 : (586237 : ℕ).Prime := (a068232_isPrime_iff _).mp (by decide +kernel)
theorem a068232_p4 : (586273 : ℕ).Prime := (a068232_isPrime_iff _).mp (by decide +kernel)

theorem a068232_c1 : Nat.count Nat.Prime 586189 = Nat.count Nat.Prime 586153 + 1 :=
  a068232_count_gap 586153 a068232_p0 36 (by norm_num) (a068232_gap_sound _ _ (by decide +kernel))
theorem a068232_c2 : Nat.count Nat.Prime 586213 = Nat.count Nat.Prime 586189 + 1 :=
  a068232_count_gap 586189 a068232_p1 24 (by norm_num) (a068232_gap_sound _ _ (by decide +kernel))
theorem a068232_c3 : Nat.count Nat.Prime 586237 = Nat.count Nat.Prime 586213 + 1 :=
  a068232_count_gap 586213 a068232_p2 24 (by norm_num) (a068232_gap_sound _ _ (by decide +kernel))
theorem a068232_c4 : Nat.count Nat.Prime 586273 = Nat.count Nat.Prime 586237 + 1 :=
  a068232_count_gap 586237 a068232_p3 36 (by norm_num) (a068232_gap_sound _ _ (by decide +kernel))

theorem a068232_run (j : ℕ) (hj : j < 5) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + j) % 12 = 1 := by
  have c1 := a068232_c1
  have c2 := a068232_c2
  have c3 := a068232_c3
  have c4 := a068232_c4
  interval_cases j
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + 0) % 12 = 586153 % 12 := by
          rw [Nat.add_zero, Nat.nth_count a068232_p0]
      _ = 1 := by norm_num
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + 1) % 12 = 586189 % 12 := by
          rw [← c1, Nat.nth_count a068232_p1]
      _ = 1 := by norm_num
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + 2) % 12 = 586213 % 12 := by
          rw [show Nat.count Nat.Prime 586153 + 2 = Nat.count Nat.Prime 586213 by omega, Nat.nth_count a068232_p2]
      _ = 1 := by norm_num
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + 3) % 12 = 586237 % 12 := by
          rw [show Nat.count Nat.Prime 586153 + 3 = Nat.count Nat.Prime 586237 by omega, Nat.nth_count a068232_p3]
      _ = 1 := by norm_num
  · calc Nat.nth Nat.Prime (Nat.count Nat.Prime 586153 + 4) % 12 = 586273 % 12 := by
          rw [show Nat.count Nat.Prime 586153 + 4 = Nat.count Nat.Prime 586273 by omega, Nat.nth_count a068232_p4]
      _ = 1 := by norm_num

theorem OMA.solution : OMA.R_oeis_a068232_R1.H1 := by
  intro n _ hn
  exact ⟨Nat.count Nat.Prime 586153, fun j hj => a068232_run j (by omega)⟩
