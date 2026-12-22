import OMAReductions.R_oeis_a273457_R1
import Mathlib

namespace OMA.A273457aux

/-- Search for a proper divisor `d' ≥ d` of `x`. -/
def cwgo : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, x => (decide (d < x) && decide (x % d = 0)) || cwgo f (d + 1) x

theorem cwgo_sound : ∀ (f d x : ℕ), 2 ≤ d → cwgo f d x = true → ¬ x.Prime := by
  intro f
  induction f with
  | zero => intro d x _ h; simp [cwgo] at h
  | succ f ih =>
    intro d x hd h
    unfold cwgo at h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with ⟨hlt, hmod⟩ | h
    · intro hp
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega
    · exact ih (d + 1) x (by omega) h

/-- Some `d ≥ 2` below the search bound properly divides `x`. -/
def cw (x : ℕ) : Bool := cwgo 2898 2 x

theorem cw_sound (x : ℕ) (h : cw x = true) : ¬ x.Prime := cwgo_sound _ 2 x (le_refl 2) h

/-- Check every `p` in a window. -/
def walk : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, p => (cw p || cw (15702604 - p)) && walk f (p + 1)

theorem walk_sound : ∀ (f p0 : ℕ), walk f p0 = true →
    ∀ p, p0 ≤ p → p < p0 + f → (cw p || cw (15702604 - p)) = true := by
  intro f
  induction f with
  | zero => intro p0 _ p h1 h2; omega
  | succ f ih =>
    intro p0 h p h1 h2
    unfold walk at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact h.1
    · exact ih (p0 + 1) h.2 p (by omega) (by omega)

theorem walk_ok : walk 1160 2803 = true := by
  decide +kernel

theorem key : ∀ p, p < 3963 → 2802 < p → (cw p || cw (15702604 - p)) = true :=
  fun p h1 h2 => walk_sound 1160 2803 walk_ok p (by omega) (by omega)

end OMA.A273457aux

open OMA.A273457aux in
theorem OMA.solution : OMA.R_oeis_a273457_R1.H1 := by
  refine ⟨7851302, by norm_num, by norm_num, ?_⟩
  rintro ⟨p, q, hp, hq, _, hsum, h1, h2⟩
  have hp1 : 2802 < p := by
    by_contra h
    have h' : p ≤ 2802 := by omega
    nlinarith
  have hp2 : p < 3963 := by
    by_contra h
    have h' : 3963 ≤ p := by omega
    nlinarith
  have hq' : q = 15702604 - p := by omega
  have hk := key p hp2 hp1
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · exact cw_sound p hk hp
  · exact cw_sound _ hk (hq' ▸ hq)
