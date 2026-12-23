import OMAStatements.S_oeis_a207375
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a207375

private lemma lm {n : ℕ} (hn : 1 ≤ n) : lowerCentral n ∈ n.divisors.filter fun d => d * d ≤ n := by
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty (⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, by omega⟩⟩ :
    (n.divisors.filter fun d => d * d ≤ n).Nonempty)
  rw [lowerCentral, hm]; exact Finset.mem_of_max hm

private lemma um {n : ℕ} (hn : 1 ≤ n) : upperCentral n ∈ n.divisors.filter fun d => n ≤ d * d := by
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty (⟨n, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, by nlinarith⟩⟩ :
    (n.divisors.filter fun d => n ≤ d * d).Nonempty)
  rw [upperCentral, hm]; exact Finset.mem_of_min hm

private lemma ul {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) (hs : n ≤ d * d) : upperCentral n ≤ d := by
  have hm : d ∈ n.divisors.filter fun x => n ≤ x * x := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, hs⟩
  obtain ⟨m, hm'⟩ := Finset.min_of_nonempty ⟨d, hm⟩
  rw [upperCentral, hm']; exact Finset.min_le_of_eq hm hm'

private lemma up {p : ℕ} (hp : p.Prime) : upperCentral p = p := by
  have hm := Finset.mem_filter.mp (um hp.one_lt.le)
  rcases hp.eq_one_or_self_of_dvd _ (Nat.mem_divisors.mp hm.1).1 with h1 | h
  · have := hp.two_le; nlinarith
  · exact h

private lemma ep {n : ℕ} (hn : 2 ≤ n) (hnp : ¬n.Prime) : ∃ p : ℕ, 1 ≤ p ∧ p < n ∧ upperCentral n < upperCentral p := by
  set q := n.minFac; have hq := Nat.minFac_prime (by omega : n ≠ 1)
  have hqs : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqd := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have h1 := ul (by omega) ⟨q, by rw [mul_comm, hqd]⟩ (by nlinarith : n ≤ (n / q) * (n / q))
  have hq2 := hq.two_le; have : 2 * (n / q) ≤ n := by nlinarith
  have hn4 : 4 ≤ n := by by_contra h; interval_cases n <;> exact hnp (by decide)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  exact ⟨p, hp.one_lt.le, lt_of_le_of_ne (by omega) fun h => hnp (h ▸ hp), by rw [up hp]; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a207375.main := by
  have hlu : ∀ {n : ℕ}, 1 ≤ n → lowerCentral n ≤ upperCentral n := fun hn => by
    have := (Finset.mem_filter.mp (lm hn)).2; have := (Finset.mem_filter.mp (um hn)).2; nlinarith
  refine ⟨fun _ => hlu, fun n hn => ?_, fun n hn => ⟨fun hr => ?_, ?_⟩⟩
  · by_cases hp : n.Prime
    · have hl : lowerCentral n = 1 := by
        have hm := Finset.mem_filter.mp (lm hp.one_lt.le)
        rcases hp.eq_one_or_self_of_dvd _ (Nat.mem_divisors.mp hm.1).1 with h1 | h
        · exact h1
        · have := hp.two_le; nlinarith
      have hu1 : upperCentral 1 = 1 := Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp (Finset.mem_filter.mp (um le_rfl)).1).1
      exact ⟨1, le_rfl, hp.one_lt, by rw [hl, hu1]⟩
    · obtain ⟨p, hp1, hpn, hlt⟩ := ep hn hp; exact ⟨p, hp1, hpn, (hlu (by omega)).trans hlt.le⟩
  · by_cases hn1 : n = 1; · exact .inl hn1
    · right; by_contra hnp; obtain ⟨p, hp1, hpn, hlt⟩ := ep (by omega) hnp; have := hr p hp1 hpn; omega
  · rintro (rfl | hp) m hm1 hmlt; · omega
    · rw [up hp]; exact (ul hm1 (dvd_refl m) (by nlinarith)).trans_lt hmlt
