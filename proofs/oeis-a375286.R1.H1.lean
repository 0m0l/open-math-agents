import OMAReductions.R_oeis_a375286_R1
import Mathlib
-- Step oeis-a375286.R1.H1: the finite range 3078 <= n <= 10000 of |a(n)| < n.
-- Credit: @lennyRug
-- One pass through 1 .. 10000 in the kernel: Omega(k) by certified trial division, the running
-- partial sum, and the bound checked at every n >= 3078.

namespace OMA.P_a375286

open OMA.S_oeis_a375286

/-- Number of prime factors with multiplicity, by trial division from `d` upwards. -/
def om : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, d, m =>
    if m < 2 then some 0
    else if m < d * d then some 1
    else if m % d = 0 then (om f d (m / d)).map (· + 1)
    else om f (d + 1) m

theorem om_sound : ∀ (f d m v : ℕ), 2 ≤ d → (∀ q : ℕ, q.Prime → q ∣ m → d ≤ q) →
    om f d m = some v → (Nat.primeFactorsList m).length = v
  | 0, _, _, _, _, _, h => by simp [om] at h
  | f + 1, d, m, v, hd, hq, h => by
    rw [om] at h
    split_ifs at h with h1 h2 h3
    · have hv : v = 0 := by simpa using h.symm
      subst hv
      interval_cases m <;> simp
    · have hv : v = 1 := by simpa using h.symm
      have hp : m.Prime := by
        rw [Nat.prime_def_le_sqrt]
        refine ⟨by omega, fun k hk hks hkm => ?_⟩
        have hk2 := Nat.le_sqrt.mp hks
        have hmf := hq (Nat.minFac k) (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd k).trans hkm)
        have hle := Nat.minFac_le (show 0 < k by omega)
        nlinarith
      rw [Nat.primeFactorsList_prime hp, hv]
      rfl
    · obtain ⟨u, hu, hv⟩ : ∃ u, om f d (m / d) = some u ∧ v = u + 1 := by
        cases hom : om f d (m / d) with
        | none => simp [hom] at h
        | some u => exact ⟨u, rfl, by simpa [hom] using h.symm⟩
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdp : d.Prime := by
        have h4 := hq (Nat.minFac d) (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd d).trans hdm)
        have h5 := Nat.minFac_le (show 0 < d by omega)
        have h6 : Nat.minFac d = d := by omega
        rw [← h6]
        exact Nat.minFac_prime (by omega)
      have ih := om_sound f d (m / d) u hd
        (fun q hqp hqd => hq q hqp (hqd.trans (Nat.div_dvd_of_dvd hdm))) hu
      have hm : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hpos : m / d ≠ 0 := by
        intro h0
        rw [h0] at hm
        omega
      have key : (Nat.primeFactorsList (d * (m / d))).length = u + 1 := by
        rw [(Nat.perm_primeFactorsList_mul hdp.ne_zero hpos).length_eq, List.length_append,
          Nat.primeFactorsList_prime hdp, ih]
        simp
        omega
      rw [hm] at key
      rw [hv]
      exact key
    · refine om_sound f (d + 1) m v (by omega) (fun q hqp hqd => ?_) h
      have h4 := hq q hqp hqd
      rcases Nat.lt_or_ge d q with h6 | h6
      · omega
      · have h7 : q = d := by omega
        subst h7
        exact absurd (Nat.mod_eq_zero_of_dvd hqd) h3

def pw : ℕ → ℤ
  | 0 => 1
  | v + 1 => -2 * pw v

theorem pw_eq (v : ℕ) : pw v = (-2 : ℤ) ^ v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [pw, ih, pow_succ]
    ring

def go : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | f + 1, n, s =>
    match om (n + 1) 2 (n + 1) with
    | none => false
    | some v =>
      (decide (n + 1 < 3078) ||
        (decide (s + pw v < ((n + 1 : ℕ) : ℤ)) && decide (-((n + 1 : ℕ) : ℤ) < s + pw v))) &&
        go f (n + 1) (s + pw v)

theorem a_succ (n : ℕ) :
    a (n + 1) = a n + (-2 : ℤ) ^ (Nat.primeFactorsList (n + 1)).length := by
  simp only [a]
  exact Finset.sum_Icc_succ_top (by omega) _

theorem go_sound : ∀ (f n : ℕ) (s : ℤ), go f n s = true → s = a n →
    ∀ m : ℕ, n < m → m ≤ n + f → 3078 ≤ m → |a m| < (m : ℤ)
  | 0, n, s, _, _ => by
    intro m h1 h2
    omega
  | f + 1, n, s, h, hs => by
    rw [go] at h
    cases hom : om (n + 1) 2 (n + 1) with
    | none => simp [hom] at h
    | some v =>
      simp only [hom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hΩ := om_sound (n + 1) 2 (n + 1) v le_rfl (fun q hq _ => hq.two_le) hom
      have ha : s + pw v = a (n + 1) := by
        rw [a_succ, ← hs, hΩ, pw_eq]
      intro m h1 h2 h3
      rcases Nat.eq_or_lt_of_le (show n + 1 ≤ m from h1) with h4 | h4
      · subst h4
        rw [← ha, abs_lt]
        rcases h.1 with h5 | h5
        · omega
        · exact ⟨h5.2, h5.1⟩
      · exact go_sound f (n + 1) (s + pw v) h.2 ha m h4 (by omega) h3

theorem go_ok : go 10000 0 0 = true := by decide +kernel

end OMA.P_a375286

theorem OMA.solution : OMA.R_oeis_a375286_R1.H1 := by
  intro n hn hle
  exact OMA.P_a375286.go_sound 10000 0 0 OMA.P_a375286.go_ok (by simp [OMA.S_oeis_a375286.a]) n
    (by omega) (by omega) hn
