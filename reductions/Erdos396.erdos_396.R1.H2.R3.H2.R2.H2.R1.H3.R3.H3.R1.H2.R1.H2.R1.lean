import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R1
import Mathlib

-- Parent reduction credited to @weed1231.
namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R1_H2_R1

private theorem factorization_eq_one_of_dvd {p m : ℕ}
    (hp : p.Prime) (hm : m ≠ 0) (hd : p ∣ m) (hs : ¬ p ^ 2 ∣ m) :
    m.factorization p = 1 := by
  have hlo := (hp.dvd_iff_one_le_factorization hm).mp hd
  have hhi : ¬ 2 ≤ m.factorization p := by
    intro h
    exact hs ((hp.pow_dvd_iff_le_factorization hm).mpr h)
  omega

private theorem one_le_high_digits {p q j : ℕ} (hp : p.Prime)
    (hj : p ≤ 2 * ((q / p ^ j) % p)) :
    1 ≤ ((Finset.Ico 1 (Nat.log p q + 2)).filter
      fun a => p ≤ 2 * ((q / p ^ (a - 1)) % p)).card := by
  have hjq : p ^ j ≤ q := by
    by_contra h
    have hlt : q < p ^ j := lt_of_not_ge h
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.mul_zero] at hj
    exact (not_le_of_gt hp.pos) hj
  have hlog : j ≤ Nat.log p q := Nat.le_log_of_pow_le hp.one_lt hjq
  refine Finset.card_pos.mpr ⟨j + 1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · simpa using hj

private theorem intermediate_primes {k n u : ℕ} (hkn : k < n)
    (hn : n + 1 = u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2)) :
    ∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      p ∣ n - i → (n - i).factorization p ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter
          fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card := by
  intro p hp hkp hp2 i hi hd
  have hF : p ∣ (2 * k).factorial := Nat.dvd_factorial hp.pos hp2
  have hsq : p ^ 2 ∣ n + 1 := by
    rw [hn]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hF 2) _) _
  have hpn : p ∣ n + 1 :=
    dvd_trans (by simpa only [pow_two] using Nat.dvd_mul_right p p) hsq
  have hsub : (n + 1) - (n - i) = i + 1 := by omega
  have hpi : p ∣ i + 1 := by
    simpa only [hsub] using Nat.dvd_sub hpn hd
  have hpile : p ≤ i + 1 := Nat.le_of_dvd (by omega) hpi
  have hip : i + 1 = p := by omega
  have hno : ¬ p ^ 2 ∣ n - i := by
    intro hbad
    have hdi : p ^ 2 ∣ i + 1 := by
      simpa only [hsub] using Nat.dvd_sub hsq hbad
    have hle : p ^ 2 ≤ i + 1 := Nat.le_of_dvd (by omega) hdi
    have hlt : p < p ^ 2 := by
      simpa only [Nat.mul_one, pow_two] using
        Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    omega
  have hmod : n % p + 1 = p := by
    have hzero := Nat.dvd_iff_mod_eq_zero.mp hpn
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at hzero
    have hr := Nat.mod_lt n hp.pos
    by_contra hne
    have hlt : n % p + 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt] at hzero
    omega
  have hdigit : p ≤ 2 * ((n / p ^ 0) % p) := by
    simp only [pow_zero, Nat.div_one]
    omega
  rw [factorization_eq_one_of_dvd hp (by omega : n - i ≠ 0) hd hno]
  exact one_le_high_digits hp hdigit

/-- Positive density of squarefree shifts outside `2 * k` meeting the two-digit tests. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∃ d : ℕ, 0 < d ∧
    ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
      X ≤ d * ((Finset.Ico X (2 * X)).filter fun u =>
        let n := u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2) - 1
        ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
          let q := (n - i) / p
          ¬ p ^ 2 ∣ n - i ∧
            (q < p * p → p ≤ 2 * (q % p) ∨ p ≤ 2 * (q / p))).card

/-- On dense intervals, the longer cofactors leave a positive fraction of candidates. -/
def H2 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∀ d : ℕ, 0 < d →
    ∃ e Y : ℕ, 2 ≤ e ∧ ∀ X : ℕ, Y ≤ X →
      let A := (Finset.Ico X (2 * X)).filter fun u =>
        let n := u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2) - 1
        ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
          let q := (n - i) / p
          ¬ p ^ 2 ∣ n - i ∧
            (q < p * p → p ≤ 2 * (q % p) ∨ p ≤ 2 * (q / p))
      let B := A.filter fun u =>
        let n := u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2) - 1
        ∃ i : ℕ, i ≤ k ∧ ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ∣ n - i ∧
          let q := (n - i) / p
          p * p ≤ q ∧ ∀ j : ℕ, 2 * ((q / p ^ j) % p) < p
      X ≤ d * A.card → e * B.card ≤ (e - 1) * A.card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ k hk
  obtain ⟨d, hd, h₁d⟩ := h₁ k hk
  obtain ⟨e, Y, he, h₂Y⟩ := h₂ k hk d hd
  obtain ⟨X, hX, hA⟩ := h₁d (Y + k + 2)
  let A := (Finset.Ico X (2 * X)).filter fun u =>
    let n := u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2) - 1
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ n - i →
      let q := (n - i) / p
      ¬ p ^ 2 ∣ n - i ∧
        (q < p * p → p ≤ 2 * (q % p) ∨ p ≤ 2 * (q / p))
  let B := A.filter fun u =>
    let n := u * ((k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2) - 1
    ∃ i : ℕ, i ≤ k ∧ ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ∣ n - i ∧
      let q := (n - i) / p
      p * p ≤ q ∧ ∀ j : ℕ, 2 * ((q / p ^ j) % p) < p
  change X ≤ d * A.card at hA
  have hcount : e * B.card ≤ (e - 1) * A.card := h₂Y X (by omega) hA
  have hApos : 0 < A.card := by
    by_contra h
    have hz : A.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hA
    omega
  have hlt : B.card < A.card := by
    have hstrict : (e - 1) * A.card < e * A.card :=
      Nat.mul_lt_mul_of_pos_right (by omega) hApos
    by_contra h
    have hle : A.card ≤ B.card := le_of_not_gt h
    exact (not_le_of_gt hstrict) ((Nat.mul_le_mul_left e hle).trans hcount)
  have hw : ∃ u, u ∈ A ∧ u ∉ B := by
    by_contra h
    have hsub : A ⊆ B := by
      intro u hu
      by_contra huB
      exact h ⟨u, hu, huB⟩
    exact (not_le_of_gt hlt) (Finset.card_le_card hsub)
  obtain ⟨u, huA, huB⟩ := hw
  have huX : X ≤ u := (Finset.mem_Ico.mp (Finset.mem_filter.mp huA).1).1
  let M := (k + 1).factorial ^ (k + 1) * (2 * k).factorial ^ 2
  let n := u * M - 1
  have hM : 1 ≤ M := Nat.succ_le_of_lt
    (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pow_pos (Nat.factorial_pos _)))
  have huM : u ≤ u * M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left u hM
  have hn : n + 1 = u * M := by
    change u * M - 1 + 1 = u * M
    omega
  have hkn : k < n := by omega
  refine ⟨u * (2 * k).factorial ^ 2, n, ?_, hkn, intermediate_primes hkn hn, ?_⟩
  · rw [hn]
    dsimp only [M]
    ac_rfl
  · intro p hp hkp i hi hdiv
    let q := (n - i) / p
    have huGood : ¬ p ^ 2 ∣ n - i ∧
        (q < p * p → p ≤ 2 * (q % p) ∨ p ≤ 2 * (q / p)) :=
      (Finset.mem_filter.mp huA).2 i hi p hp hkp hdiv
    have hdigit : ∃ j : ℕ, p ≤ 2 * ((q / p ^ j) % p) := by
      by_cases hs : q < p * p
      · rcases huGood.2 hs with hzero | hone
        · exact ⟨0, by simpa only [pow_zero, Nat.div_one] using hzero⟩
        · have hq : q / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr hs
          exact ⟨1, by simpa only [pow_one, Nat.mod_eq_of_lt hq] using hone⟩
      · by_contra h
        apply huB
        refine Finset.mem_filter.mpr ⟨huA, i, hi, p, hp, hkp, hdiv, le_of_not_gt hs, ?_⟩
        intro j
        exact lt_of_not_ge (fun hj => h ⟨j, hj⟩)
    obtain ⟨j, hj⟩ := hdigit
    rw [factorization_eq_one_of_dvd hp (by omega : n - i ≠ 0) hdiv huGood.1, pow_one]
    exact one_le_high_digits hp hj

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R1_H2_R1
