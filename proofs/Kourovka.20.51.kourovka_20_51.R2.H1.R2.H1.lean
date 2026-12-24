import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2
import Mathlib

-- Step Kourovka.20.51.kourovka_20_51.R2.H1.R2.H1: kernel-checked trial-division certificate (witness d < 40) for every prime 3 < t <= 1000.

namespace OMA_K2051

/-- Trial-division check that every prime factor `q` of `n` (all of which are `≥ p`)
satisfies `d ∣ q - 1`. -/
def chk (d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => decide (n = 1)
  | f + 1, n, p =>
    if n = 1 then true
    else if n = 0 then false
    else if n < p * p then decide ((n - 1) % d = 0)
    else if n % p = 0 then decide ((p - 1) % d = 0) && chk d f (n / p) p
    else chk d f n (p + 1)

lemma chk_sound (d : ℕ) : ∀ f n p : ℕ, 2 ≤ p → (∀ q, q.Prime → q ∣ n → p ≤ q) →
    chk d f n p = true → ∀ q, q.Prime → q ∣ n → d ∣ q - 1 := by
  intro f
  induction f with
  | zero =>
    intro n p _ _ h q hq hqn
    simp only [chk, decide_eq_true_eq] at h
    subst h
    have := Nat.le_of_dvd one_pos hqn
    have := hq.two_le
    omega
  | succ f ih =>
    intro n p hp hinv h q hq hqn
    simp only [chk] at h
    split_ifs at h with h1 h0 hlt hmod
    · subst h1
      have := Nat.le_of_dvd one_pos hqn
      have := hq.two_le
      omega
    · rw [decide_eq_true_eq] at h
      obtain ⟨m, rfl⟩ := hqn
      have hm0 : m ≠ 0 := by rintro rfl; simp at h0
      by_cases hm1 : m = 1
      · subst hm1
        rw [mul_one] at h
        exact Nat.dvd_of_mod_eq_zero h
      · exfalso
        have hr := Nat.minFac_prime hm1
        have hrm : m.minFac ∣ m := Nat.minFac_dvd m
        have h1' : p ≤ m.minFac := hinv _ hr (Dvd.dvd.mul_left hrm q)
        have h2' : p ≤ q := hinv q hq (Dvd.intro m rfl)
        have h3' : m.minFac ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrm
        have : p * p ≤ q * m := Nat.mul_le_mul h2' (h1'.trans h3')
        omega
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hpd, hrec⟩ := h
      have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpprime : p.Prime := by
        have hp1 : p ≠ 1 := by omega
        have hr := Nat.minFac_prime hp1
        have h1' : p ≤ p.minFac := hinv _ hr ((Nat.minFac_dvd p).trans hpn)
        have h2' : p.minFac ≤ p := Nat.minFac_le (by omega)
        have : p.minFac = p := le_antisymm h2' h1'
        rw [← this]; exact hr
      have hn : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
      rw [hn] at hqn
      rcases (Nat.Prime.dvd_mul hq).mp hqn with hqp | hqr
      · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp hqp
        subst this
        exact Nat.dvd_of_mod_eq_zero hpd
      · refine ih (n / p) p hp ?_ hrec q hq hqr
        intro q' hq' hq'd
        exact hinv q' hq' (hq'd.trans (Nat.div_dvd_of_dvd hpn))
    · refine ih n (p + 1) (by omega) ?_ h q hq hqn
      intro q' hq' hq'd
      have := hinv q' hq' hq'd
      rcases Nat.eq_or_lt_of_le this with he | hl
      · subst he
        exact absurd (Nat.mod_eq_zero_of_dvd hq'd) hmod
      · omega

lemma cert : (List.range 1001).all (fun t => decide (t ≤ 3) || decide (t % 2 = 0) ||
    decide (t = 645) || decide (t = 891) || decide (t = 939) ||
    (List.range 40).any (fun d => decide (d % 2 = 1) && decide (1 < d) && decide (d < t) &&
      chk d (d * (t - d) + 2) (d * (t - d) + 1) 2)) = true := by
  decide +kernel

end OMA_K2051

open OMA_K2051 in
theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R2.H1 := by
  intro t ht h3 h1000
  have hc := List.all_eq_true.mp cert t (List.mem_range.mpr (by omega))
  have hodd : t % 2 = 1 := by
    by_contra hne
    rcases ht.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  have h645 : t ≠ 645 := by rintro rfl; norm_num at ht
  have h891 : t ≠ 891 := by rintro rfl; norm_num at ht
  have h939 : t ≠ 939 := by rintro rfl; norm_num at ht
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at hc
  rcases hc with ((((hc | hc) | hc) | hc) | hc) | ⟨d, _, ⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩
  · omega
  · omega
  · exact absurd hc h645
  · exact absurd hc h891
  · exact absurd hc h939
  · refine ⟨d, hd2, hd3, Nat.odd_iff.mpr hd1, ?_⟩
    intro p hp hpd
    refine chk_sound d _ _ 2 le_rfl ?_ hd4 p hp hpd
    intro q hq _
    exact hq.two_le
