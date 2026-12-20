import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1
import Mathlib

/-!
A coprime family of at least seven positive integers whose prime factors are all at most 3
contains a pair `x`, `y` with `gcd x y * card ≤ x`.

Every member is `2 ^ i * 3 ^ j`. Let `I` and `J` be the largest exponents. The family has a
power of 3 and a power of 2, since its gcd is 1. A member with exponent `I` paired with the
power of 3 gives ratio at least `2 ^ I`. A member with exponent `J` paired with the power of 2
gives ratio at least `3 ^ J`. If both `2 ^ I` and `3 ^ J` are below the size, then the size
bound `(I + 1) * (J + 1)` forces `I = 3` and `J = 2`. The family then has at least 10 of the
12 divisors of 72, and one of the pairs `(24, 1)`, `(72, 2)`, `(36, 3)` lies in it.
-/

theorem OMA.E402.sq_le_two_pow : ∀ n : ℕ, 6 ≤ n → (n + 1) ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

theorem OMA.E402.sq_le_three_pow : ∀ n : ℕ, 2 ≤ n → (n + 1) ^ 2 ≤ 3 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3 k]
    nlinarith

theorem OMA.E402.core (I J m : ℕ) (hm : 7 ≤ m) (hc : m ≤ (I + 1) * (J + 1))
    (h2 : 2 ^ I < m) (h3 : 3 ^ J < m) : I = 3 ∧ J = 2 := by
  have hI : I ≤ 5 := by
    by_contra hI
    push Not at hI
    have e2 := OMA.E402.sq_le_two_pow I (by omega)
    by_cases hJ : 2 ≤ J
    · have e3 := OMA.E402.sq_le_three_pow J hJ
      have hlt : 2 ^ I * 3 ^ J < ((I + 1) * (J + 1)) * ((I + 1) * (J + 1)) :=
        Nat.mul_lt_mul'' (by omega) (by omega)
      have hge : (I + 1) ^ 2 * (J + 1) ^ 2 ≤ 2 ^ I * 3 ^ J := Nat.mul_le_mul e2 e3
      nlinarith
    · have hJ1 : J + 1 ≤ 2 := by omega
      have hle : (I + 1) * (J + 1) ≤ (I + 1) * 2 := Nat.mul_le_mul_left _ hJ1
      nlinarith
  have hJ : J ≤ 4 := by
    by_contra hJ
    push Not at hJ
    have e3 := OMA.E402.sq_le_three_pow J (by omega)
    have hle : (I + 1) * (J + 1) ≤ 6 * (J + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  interval_cases I <;> interval_cases J <;> norm_num at h2 h3 hc ⊢ <;> omega

theorem OMA.E402.pair2 (a b c m : ℕ) (hm : m ≤ 2 ^ a) :
    (2 ^ a * 3 ^ b).gcd (3 ^ c) * m ≤ 2 ^ a * 3 ^ b := by
  have hcop : Nat.Coprime ((2 ^ a * 3 ^ b).gcd (3 ^ c)) (2 ^ a) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (Nat.Coprime.pow _ _ (by norm_num))
  have hg : (2 ^ a * 3 ^ b).gcd (3 ^ c) ∣ 3 ^ b :=
    hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
  have hle := Nat.le_of_dvd (by positivity) hg
  calc (2 ^ a * 3 ^ b).gcd (3 ^ c) * m ≤ 3 ^ b * 2 ^ a := Nat.mul_le_mul hle hm
    _ = 2 ^ a * 3 ^ b := by ring

theorem OMA.E402.pair3 (a b c m : ℕ) (hm : m ≤ 3 ^ b) :
    (2 ^ a * 3 ^ b).gcd (2 ^ c) * m ≤ 2 ^ a * 3 ^ b := by
  have hcop : Nat.Coprime ((2 ^ a * 3 ^ b).gcd (2 ^ c)) (3 ^ b) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) (Nat.Coprime.pow _ _ (by norm_num))
  have hg : (2 ^ a * 3 ^ b).gcd (2 ^ c) ∣ 2 ^ a :=
    hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  have hle := Nat.le_of_dvd (by positivity) hg
  exact Nat.mul_le_mul hle hm

theorem OMA.E402.count :
    ∀ a ∈ ({24, 1} : Finset ℕ), ∀ b ∈ ({72, 2} : Finset ℕ), ∀ c ∈ ({36, 3} : Finset ℕ),
      (({1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72} : Finset ℕ).filter
        (fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c)).card = 9 := by
  decide

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1.H1 := by
  intro B h0 hgcd hcard _ hsmooth
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hshape : ∀ z ∈ B, ∃ i j : ℕ, z = 2 ^ i * 3 ^ j := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    obtain ⟨i, w, hw2, hzw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz0 2 (by norm_num)
    have hw0 : w ≠ 0 := by
      intro hw
      rw [hw, mul_zero] at hzw
      exact hz0 hzw
    obtain ⟨j, v, hv3, hwv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw0 3 (by norm_num)
    have hv1 : v = 1 := by
      by_contra hv
      have hp := Nat.minFac_prime hv
      have hd : v.minFac ∣ v := Nat.minFac_dvd v
      have hdz : v.minFac ∣ z := by
        rw [hzw, hwv]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _
      have hle := hsmooth z hz _ hp hdz
      have h2le := hp.two_le
      have hv2 : ¬ 2 ∣ v := fun h => hw2 (hwv ▸ Dvd.dvd.mul_left h _)
      have hcase : v.minFac = 2 ∨ v.minFac = 3 := by omega
      rcases hcase with h | h
      · exact hv2 (h ▸ hd)
      · exact hv3 (h ▸ hd)
    exact ⟨i, j, by rw [hzw, hwv, hv1, mul_one]⟩
  choose! fi fj hf using hshape
  obtain ⟨xI, hxI, hxIe⟩ := Finset.exists_mem_eq_sup B hne fi
  obtain ⟨xJ, hxJ, hxJe⟩ := Finset.exists_mem_eq_sup B hne fj
  have hnot2 : ¬ ∀ y ∈ B, 2 ∣ y := by
    intro hall
    have h2 : 2 ∣ B.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at h2
    exact Nat.prime_two.not_dvd_one h2
  have hnot3 : ¬ ∀ y ∈ B, 3 ∣ y := by
    intro hall
    have h3 : 3 ∣ B.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at h3
    exact Nat.prime_three.not_dvd_one h3
  push Not at hnot2 hnot3
  obtain ⟨y2, hy2B, hy2⟩ := hnot2
  obtain ⟨y3, hy3B, hy3⟩ := hnot3
  by_cases hA : B.card ≤ 2 ^ B.sup fi
  · refine ⟨xI, hxI, y2, hy2B, ?_⟩
    have hx := hf xI hxI
    have hy := hf y2 hy2B
    have hi0 : fi y2 = 0 := by
      by_contra h
      apply hy2
      rw [hy]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 h) _
    rw [hi0, pow_zero, one_mul] at hy
    have hm : B.card ≤ 2 ^ fi xI := by
      rw [← hxIe]
      exact hA
    have key := OMA.E402.pair2 (fi xI) (fj xI) (fj y2) B.card hm
    rw [← hx, ← hy] at key
    exact key
  · by_cases hB : B.card ≤ 3 ^ B.sup fj
    · refine ⟨xJ, hxJ, y3, hy3B, ?_⟩
      have hx := hf xJ hxJ
      have hy := hf y3 hy3B
      have hj0 : fj y3 = 0 := by
        by_contra h
        apply hy3
        rw [hy]
        exact Dvd.dvd.mul_left (dvd_pow_self 3 h) _
      rw [hj0, pow_zero, mul_one] at hy
      have hm : B.card ≤ 3 ^ fj xJ := by
        rw [← hxJe]
        exact hB
      have key := OMA.E402.pair3 (fi xJ) (fj xJ) (fi y3) B.card hm
      rw [← hx, ← hy] at key
      exact key
    · push Not at hA hB
      have hcardle : B.card ≤ (B.sup fi + 1) * (B.sup fj + 1) := by
        have hsub : B ⊆ ((Finset.range (B.sup fi + 1)) ×ˢ (Finset.range (B.sup fj + 1))).image
            (fun p => 2 ^ p.1 * 3 ^ p.2) := by
          intro z hz
          rw [Finset.mem_image]
          exact ⟨(fi z, fj z), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz)),
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz))⟩, (hf z hz).symm⟩
        calc B.card
            ≤ (((Finset.range (B.sup fi + 1)) ×ˢ (Finset.range (B.sup fj + 1))).image
                (fun p => 2 ^ p.1 * 3 ^ p.2)).card := Finset.card_le_card hsub
          _ ≤ ((Finset.range (B.sup fi + 1)) ×ˢ (Finset.range (B.sup fj + 1))).card :=
              Finset.card_image_le
          _ = (B.sup fi + 1) * (B.sup fj + 1) := by
              rw [Finset.card_product, Finset.card_range, Finset.card_range]
      obtain ⟨hI3, hJ2⟩ := OMA.E402.core _ _ _ hcard hcardle hA hB
      rw [hI3] at hA
      rw [hJ2] at hB
      rw [hI3, hJ2] at hcardle
      have hS : ∀ z ∈ B, z ∈ ({1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72} : Finset ℕ) := by
        intro z hz
        have hi : fi z ≤ 3 := by
          have := Finset.le_sup (f := fi) hz
          omega
        have hj : fj z ≤ 2 := by
          have := Finset.le_sup (f := fj) hz
          omega
        have hzz := hf z hz
        obtain ⟨i, hi', j, hj', hzij⟩ : ∃ i ≤ 3, ∃ j ≤ 2, z = 2 ^ i * 3 ^ j :=
          ⟨fi z, hi, fj z, hj, hzz⟩
        rw [hzij]
        interval_cases i <;> interval_cases j <;> decide
      by_contra hcon
      push Not at hcon
      have p1 : ∃ a ∈ ({24, 1} : Finset ℕ), a ∉ B := by
        by_contra h
        push Not at h
        have hlt := hcon 24 (h 24 (by decide)) 1 (h 1 (by decide))
        norm_num at hlt
        omega
      have p2 : ∃ a ∈ ({72, 2} : Finset ℕ), a ∉ B := by
        by_contra h
        push Not at h
        have hlt := hcon 72 (h 72 (by decide)) 2 (h 2 (by decide))
        norm_num at hlt
        omega
      have p3 : ∃ a ∈ ({36, 3} : Finset ℕ), a ∉ B := by
        by_contra h
        push Not at h
        have hlt := hcon 36 (h 36 (by decide)) 3 (h 3 (by decide))
        norm_num at hlt
        omega
      obtain ⟨a, ha, haB⟩ := p1
      obtain ⟨b, hb, hbB⟩ := p2
      obtain ⟨c, hc, hcB⟩ := p3
      have hsub : B ⊆ ({1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72} : Finset ℕ).filter
          (fun z => z ≠ a ∧ z ≠ b ∧ z ≠ c) := by
        intro z hz
        rw [Finset.mem_filter]
        exact ⟨hS z hz, fun h => haB (h ▸ hz), fun h => hbB (h ▸ hz), fun h => hcB (h ▸ hz)⟩
      have hle := Finset.card_le_card hsub
      rw [OMA.E402.count a ha b hb c hc] at hle
      omega
