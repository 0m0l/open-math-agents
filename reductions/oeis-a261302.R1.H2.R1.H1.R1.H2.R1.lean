import OMAReductions.R_oeis_a261302_R1_H2_R1_H1_R1

-- Reduction oeis-a261302.R1.H2.R1.H1.R1.H2.R1 of step oeis-a261302.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a261302_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (gcd_candidate gcd_dvd_candidate)
open OMA.R_oeis_a261302_R1_H2_R1_H1_R1 (cycle_loss)

private def jump (n : ℕ) : ℕ := (a n).gcd (2 * n + 1)

private theorem first_jump_factors (start n : ℕ) (hs : 27 ≤ start) (hn : start < n)
    (hz : a start = 0) (hpos : 0 < a n) (hp : ∀ j, start < j → j < n → 0 < a j)
    (hfirst : ∀ j, start < j → j < n → jump j = 1)
    (hwide : (6 * start + 5).sqrt < jump n - 1) :
    ∃ q : ℕ, q.Prime ∧ (jump n).Prime ∧ q < jump n ∧ jump n < 2 * q ∧
      q % 3 = 1 ∧ jump n % 3 = 2 ∧ 6 * start + 5 = q * jump n := by
  let C := 6 * start + 5
  let L (j : ℕ) := 3 * (j - (start + 1)) + 2
  let d := jump n
  have hlinear (j : ℕ) (hjs : start < j) (hjn : j ≤ n) : a j + j = 3 * start + 2 := by
    have h := cycle_loss start j (by omega) hz hjs (fun m hm hmj => hp m hm (by omega))
    have hsum : (∑ m ∈ Finset.Ioo start j, ((a m).gcd (2 * m + 1) - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hm
      change jump m - 1 = 0
      rw [hfirst m hl (by omega)]
    rw [hsum, Nat.add_zero] at h
    exact h
  have hCandidate (j : ℕ) (hjs : start < j) (hjn : j ≤ n) : 2 * a j + (2 * j + 1) = C := by
    have := hlinear j hjs hjn
    dsimp [C]
    omega
  have hDecomp (j : ℕ) (hjs : start < j) (hjn : j ≤ n) : C = 3 * a j + L j := by
    have := hlinear j hjs hjn
    dsimp [C, L]
    omega
  have hdC : d ∣ C := (hCandidate n hn le_rfl) ▸ gcd_dvd_candidate (a n) n
  have hdA : d ∣ a n := Nat.gcd_dvd_left _ _
  have hd2 : 2 ≤ d := by change (6 * start + 5).sqrt < d - 1 at hwide; omega
  have hdlt : d < C := by
    have hdiv : d ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have hdle := Nat.le_of_dvd (by omega : 0 < 2 * n + 1) hdiv
    have hC := hCandidate n hn le_rfl
    omega
  have hCnp : ¬ C.Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp hdC with h1 | he <;> omega
  let q := C.minFac
  have hqP : q.Prime := Nat.minFac_prime (by dsimp [C]; omega)
  have hqC : q ∣ C := Nat.minFac_dvd C
  have hq3 : 3 ≤ q := by
    rcases hqC with ⟨k, hk⟩
    have hq2 := hqP.two_le
    by_contra! hlt
    have he : q = 2 := by omega
    rw [he] at hk
    dsimp [C] at hk
    omega
  have hqResidue : q % 3 = 1 ∨ q % 3 = 2 := by
    have hd := hqC
    by_contra! h
    have h3q : 3 ∣ q := by omega
    have h3C := h3q.trans hd
    dsimp [C] at h3C
    omega
  have hqSqrt : q ≤ C.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by dsimp [C]; omega) hCnp)
  have hqd : q < d := by change C.sqrt < d - 1 at hwide; omega
  let R := if q % 3 = 1 then 2 * q else q
  have hRmod : R % 3 = 2 := by
    rcases hqResidue with h | h
    · dsimp [R]; rw [if_pos h]; omega
    · dsimp [R]; rw [if_neg (by omega : q % 3 ≠ 1)]; omega
  have hRge : 2 ≤ R := by dsimp [R]; split <;> omega
  have hRd : q ∣ R := by
    dsimp [R]
    split
    · exact dvd_mul_left q 2
    · exact dvd_rfl
  let b := start + 1 + R / 3
  have hb : start < b := by dsimp [b]; omega
  have hbR : L b = R := by dsimp [L, b]; omega
  have hnb : n ≤ b := by
    by_contra! hbn
    have hsum := hDecomp b hb (by omega)
    rw [hbR] at hsum
    have hqA3 : q ∣ 3 * a b := (Nat.dvd_add_iff_left hRd).mpr (hsum ▸ hqC)
    have hqA : q ∣ a b := (hqP.dvd_mul.mp hqA3).resolve_left (by
      intro hd
      have he := Nat.le_of_dvd (by decide : 0 < 3) hd
      have h3 := hqC
      have hqeq : q = 3 := by omega
      rw [hqeq] at h3
      dsimp [C] at h3
      omega)
    have hqG := gcd_candidate (a b) b q hqA ((hCandidate b hb (by omega)).symm ▸ hqC)
    change q ∣ jump b at hqG
    rw [hfirst b hb hbn] at hqG
    have := Nat.dvd_one.mp hqG
    omega
  have hLR : L n ≤ R := by dsimp [L, b] at *; omega
  have hRmax : R ≤ 2 * q := by dsimp [R]; split <;> omega
  have hdL : d ∣ L n := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdA 3)).mpr
    ((hDecomp n hn le_rfl) ▸ hdC)
  obtain ⟨k, hk⟩ := hdL
  have hLpos : 0 < L n := by dsimp [L]; omega
  have hk1 : k = 1 := by
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      rw [he, Nat.mul_zero] at hk
      omega
    by_contra h
    have hk2 : 2 ≤ k := by omega
    have hle := Nat.mul_le_mul_left d hk2
    omega
  rw [hk1, Nat.mul_one] at hk
  have hdMod : d % 3 = 2 := by rw [← hk]; dsimp [L]; omega
  have hqMod : q % 3 = 1 := by
    by_contra h
    have hR : R = q := if_neg h
    omega
  have hdSmall : d < 2 * q := by
    have hdOdd : d ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    by_contra! h
    have he : d = 2 * q := by omega
    rw [he] at hdOdd
    exact (by omega : ¬ 2 ∣ 2 * n + 1) ((dvd_mul_right 2 q).trans hdOdd)
  have hdP : d.Prime := by
    by_contra hdnp
    have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le
      ((Nat.minFac_dvd d).trans hdC)
    have hle := Nat.pow_le_pow_left hmin 2
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < d) hdnp
    have htwo := Nat.mul_le_mul_left q hqP.two_le
    nlinarith only [hle, hsq, htwo, hdSmall]
  obtain ⟨c, hc⟩ := hdC
  have hcd : c < d := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d h
    have hsqrt : C < d * d := Nat.sqrt_lt.mp (by change C.sqrt < d - 1 at hwide; omega)
    omega
  have hqc : q ∣ c := (hqP.dvd_mul.mp (hc ▸ hqC)).resolve_left (fun hd => by
    rcases (Nat.dvd_prime hdP).mp hd with h | h <;> omega)
  obtain ⟨k, hk⟩ := hqc
  have hcpos : 0 < c := by
    by_contra! h
    have he : c = 0 := by omega
    rw [he, Nat.mul_zero] at hc
    dsimp [C] at hc
    omega
  have hk1 : k = 1 := by
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      rw [he, Nat.mul_zero] at hk
      omega
    by_contra h
    have hmul := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
    omega
  refine ⟨q, hqP, hdP, hqd, hdSmall, hqMod, hdMod, ?_⟩
  rw [hk1, Nat.mul_one] at hk
  change C = q * d
  rw [hc, hk, Nat.mul_comm]

private def bound (start stop : ℕ) : Prop :=
  let S := Finset.Ioo start stop
  (∑ j ∈ S, (jump j - 1)) ≤ (S.filter fun j => 1 < jump j).card * (6 * start + 5).sqrt

def H1 : Prop := ∀ start stop n : ℕ, 27 ≤ start → start < n → n < stop →
  a start = 0 → a stop = 0 → (∀ j, start < j → j < stop → 0 < a j) →
  (∀ j, start < j → j < n → jump j = 1) → (6 * start + 5).sqrt < jump n - 1 →
  (∃ q : ℕ, q.Prime ∧ (jump n).Prime ∧ q < jump n ∧ jump n < 2 * q ∧
    q % 3 = 1 ∧ jump n % 3 = 2 ∧ 6 * start + 5 = q * jump n) → bound start stop

def H2 : Prop := ∀ start stop n : ℕ, 27 ≤ start → start < n → n < stop →
  a start = 0 → a stop = 0 → (∀ j, start < j → j < stop → 0 < a j) →
  (∃ j, start < j ∧ j < n ∧ 1 < jump j) →
  (6 * start + 5).sqrt < jump n - 1 → bound start stop

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 start stop hs hss hz he hbetween
  change bound start stop
  by_cases hEx : ∃ n, start < n ∧ n < stop ∧ (6 * start + 5).sqrt < jump n - 1
  · obtain ⟨n, hns, hnt, hwide⟩ := hEx
    by_cases hprev : ∃ j, start < j ∧ j < n ∧ 1 < jump j
    · exact h2 start stop n hs hns hnt hz he hbetween hprev hwide
    · have hf : ∀ j, start < j → j < n → jump j = 1 := by
        intro j hj hlt
        have hp := hbetween j hj (by omega)
        have hpos : 0 < jump j := Nat.gcd_pos_of_pos_left _ hp
        have hle : ¬ 1 < jump j := fun h => hprev ⟨j, hj, hlt, h⟩
        omega
      exact h1 start stop n hs hns hnt hz he hbetween hf hwide
        (first_jump_factors start n hs hns hz (hbetween n hns hnt)
          (fun j hj hlt => hbetween j hj (by omega)) hf hwide)
  have hPoint (n : ℕ) (hns : start < n) (hnt : n < stop) : jump n - 1 ≤ (6 * start + 5).sqrt :=
    Nat.le_of_not_gt fun hw => hEx ⟨n, hns, hnt, hw⟩
  let S := Finset.Ioo start stop
  change (∑ j ∈ S, (jump j - 1)) ≤ (S.filter fun j => 1 < jump j).card * (6 * start + 5).sqrt
  calc
    _ = ∑ j ∈ S.filter (fun j => 1 < jump j), (jump j - 1) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> omega
    _ ≤ ∑ _j ∈ S.filter (fun j => 1 < jump j), (6 * start + 5).sqrt := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn, _⟩ := Finset.mem_filter.mp hn
      obtain ⟨hns, hnt⟩ := Finset.mem_Ioo.mp hn
      exact hPoint n hns hnt
    _ = _ := by simp [Nat.mul_comm]

end OMA.R_oeis_a261302_R1_H2_R1_H1_R1_H2_R1
