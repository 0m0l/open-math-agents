import OMAReductions.R_oeis_a088643_R3

-- Problem: oeis-a088643.R3.H1 (Reduction R1)
-- Unconditionally proves that every qualifying `n` satisfies `13 ≤ n`, `23 ≤ p`, `p.Prime`,
-- `n < p`, and `p ≤ 2 * n - 3`, and splits the remaining coverage problem cleanly by the
-- prime gap `2 * n - 1 - p`: minimal composite gap `p = 2 * n - 3` (`H1`) vs larger prime
-- gaps `p ≤ 2 * n - 5` (`H2`).

namespace OMA.R_oeis_a088643_R3_H1_R1

open OMA.S_oeis_a088643

private lemma topPrime_props {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ (2 * n - 1).Prime) :
    let p := Nat.findGreatest Nat.Prime (2 * n - 1)
    p.Prime ∧ n < p ∧ p ≤ 2 * n - 3 := by
  intro p
  obtain ⟨q, hq_p, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hq_le' : q ≤ 2 * n - 1 := by
    have hne : q ≠ 2 * n := by
      intro heq
      have h2dvd : 2 ∣ q := ⟨n, heq⟩
      have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_p).1 h2dvd |>.symm
      omega
    omega
  have hp_ge : q ≤ p := Nat.le_findGreatest hq_le' hq_p
  have hp_p : p.Prime := Nat.findGreatest_spec (P := Nat.Prime) (m := q) hq_le' hq_p
  have hp_le1 : p ≤ 2 * n - 1 := Nat.findGreatest_le (2 * n - 1)
  have hp_ne1 : p ≠ 2 * n - 1 := fun h => hcomp (h ▸ hp_p)
  have hp_ne2 : p ≠ 2 * n - 2 := by
    intro h
    have h2dvd : 2 ∣ p := ⟨n - 1, by omega⟩
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_p).1 h2dvd |>.symm
    omega
  exact ⟨hp_p, by omega, by omega⟩

private lemma qualifying_ge_13 {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ (2 * n - 1).Prime)
    (hnot_twin : ¬ (Nat.findGreatest Nat.Prime (2 * n - 1) - 2).Prime) :
    13 ≤ n ∧ 23 ≤ Nat.findGreatest Nat.Prime (2 * n - 1) := by
  obtain ⟨hp_p, hp_gt, hp_le⟩ := topPrime_props hn hcomp
  have hn13 : 13 ≤ n := by
    by_contra hlt
    have hle : n ≤ 12 := by omega
    interval_cases n
    · exact hcomp (by decide)
    · exact hcomp (by decide)
    · exact hcomp (by decide)
    · have hp7 : Nat.findGreatest Nat.Prime (2 * 5 - 1) = 7 := by
        apply le_antisymm
        · exact hp_le
        · exact Nat.le_findGreatest (by decide) (by decide : Nat.Prime 7)
      rw [hp7] at hnot_twin
      exact hnot_twin (by decide)
    · exact hcomp (by decide)
    · exact hcomp (by decide)
    · have hp13 : Nat.findGreatest Nat.Prime (2 * 8 - 1) = 13 := by
        apply le_antisymm
        · exact hp_le
        · exact Nat.le_findGreatest (by decide) (by decide : Nat.Prime 13)
      rw [hp13] at hnot_twin
      exact hnot_twin (by decide)
    · exact hcomp (by decide)
    · exact hcomp (by decide)
    · have hp19 : Nat.findGreatest Nat.Prime (2 * 11 - 1) = 19 := by
        apply le_antisymm
        · exact hp_le
        · exact Nat.le_findGreatest (by decide) (by decide : Nat.Prime 19)
      rw [hp19] at hnot_twin
      exact hnot_twin (by decide)
    · exact hcomp (by decide)
  have hp23 : 23 ≤ Nat.findGreatest Nat.Prime (2 * n - 1) := by
    exact Nat.le_findGreatest (by omega : 23 ≤ 2 * n - 1) (by decide : Nat.Prime 23)
  exact ⟨hn13, hp23⟩

/-- Minimal composite gap (`p = 2 * n - 3`, so `p - n = n - 3`): all `1 ≤ x < n - 3` occur
    in `row n` for every qualifying `n ≥ 13`. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ¬ (2 * n - 1).Prime →
    let p := Nat.findGreatest Nat.Prime (2 * n - 1)
    p.Prime → 23 ≤ p → p = 2 * n - 3 → ¬ (p - 2).Prime →
      ∀ x : ℕ, 1 ≤ x → x < n - 3 → x ∈ row n

/-- Larger prime gaps (`p ≤ 2 * n - 5`): all `1 ≤ x < p - n` occur in `row n` for every
    qualifying `n ≥ 13`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ¬ (2 * n - 1).Prime →
    let p := Nat.findGreatest Nat.Prime (2 * n - 1)
    p.Prime → 23 ≤ p → n < p → p ≤ 2 * n - 5 → ¬ (p - 2).Prime →
      ∀ x : ℕ, 1 ≤ x → x < p - n → x ∈ row n

theorem main : H1 → H2 → OMA.R_oeis_a088643_R3.H1 := by
  intro h1 h2 n hn hcomp
  dsimp only
  set p := Nat.findGreatest Nat.Prime (2 * n - 1)
  intro hnot_twin x hx1 hxp
  obtain ⟨hp_p, hp_gt, hp_le⟩ := topPrime_props hn hcomp
  obtain ⟨hn13, hp23⟩ := qualifying_ge_13 hn hcomp hnot_twin
  by_cases hgap : p = 2 * n - 3
  · exact h1 n hn13 hcomp hp_p hp23 hgap hnot_twin x hx1 (by omega)
  · have hodd : p ≠ 2 * n - 4 := by
      intro h
      have h2dvd : 2 ∣ p := ⟨n - 2, by omega⟩
      have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_p).1 h2dvd |>.symm
      omega
    exact h2 n hn13 hcomp hp_p hp23 hp_gt (by omega) hnot_twin x hx1 hxp

end OMA.R_oeis_a088643_R3_H1_R1
