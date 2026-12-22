import OMAReductions.R_oeis_a249943_R1

/-!
# A249943, step R1.H2.R1: entry-index equivalence, finite sharp prefix, and parity/prime split

Reduces `OMA.R_oeis_a249943_R1.H2` (`∀ n ≥ 1, 19 * b n ≤ 43 * n`) to three structural cases
for `m > 19` (`Even m`, `Odd m ∧ ¬ m.Prime`, and `m.Prime`), proving inside `main`:
1. The per-element entry-index equivalence (`∀ m, 1 ≤ m → m ≤ n → ∃ i ≥ 1, 19 * i ≤ 43 * m ∧ y i = m`
   implies `19 * b n ≤ 43 * n` via `Nat.sInf_le` on `43 * n / 19`).
2. The sharp finite prefix `1 ≤ m ≤ 19` (up to `b 19 = 43`, where `19 * 43 = 43 * 19`) by
   kernel-checked evaluation of the first 43 terms of `y`.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1
open OMA.S_oeis_a249943

/-- Entry bound `19 * i ≤ 43 * m` for even `m > 19`. -/
def H1 : Prop :=
  ∀ m : ℕ, 19 < m → Even m → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

/-- Entry bound `19 * i ≤ 43 * m` for odd composite `m > 19`. -/
def H2 : Prop :=
  ∀ m : ℕ, 19 < m → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

/-- Entry bound `19 * i ≤ 43 * p` for odd primes `p > 19`. -/
def H3 : Prop :=
  ∀ p : ℕ, 19 < p → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a249943_R1.H2 := by
  intro h1 h2 h3
  let pref : List ℕ :=
    [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22,
     39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49,
     38, 63, 19]
  have hcop_iff : ∀ (x y : ℕ), 0 < y →
      (Nat.gcd x y = 1 ↔ ∀ p ∈ Finset.Icc 2 y, ¬ (x % p = 0 ∧ y % p = 0)) := by
    intro x y hy
    have hgpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
    have hgle : Nat.gcd x y ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)
    constructor
    · intro hg p hp ⟨hpx, hpy⟩
      rw [Finset.mem_Icc] at hp
      have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpx) (Nat.dvd_of_mod_eq_zero hpy)
      rw [hg] at hd
      have := Nat.le_of_dvd Nat.one_pos hd
      omega
    · intro h
      by_contra hne
      exact h (Nat.gcd x y) (Finset.mem_Icc.mpr ⟨by omega, hgle⟩)
        ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x y),
         Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right x y)⟩
  have hncop_iff : ∀ (x y : ℕ), 0 < y →
      (1 < Nat.gcd x y ↔ ∃ p ∈ Finset.Icc 2 y, x % p = 0 ∧ y % p = 0) := by
    intro x y hy
    have hgpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
    have hgle : Nat.gcd x y ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)
    constructor
    · intro hg
      exact ⟨Nat.gcd x y, Finset.mem_Icc.mpr ⟨hg, hgle⟩,
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x y),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right x y)⟩
    · rintro ⟨p, hp, hpx, hpy⟩
      rw [Finset.mem_Icc] at hp
      have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hpx) (Nat.dvd_of_mod_eq_zero hpy)
      exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd hgpos hd)
  have hnext : ∀ (l : List ℕ) (c : ℕ),
      0 < l.getD 0 0 → 0 < l.getD 1 0 →
      (0 < c ∧ c ∉ l ∧
        (∀ p ∈ Finset.Icc 2 (l.getD 0 0), ¬ (c % p = 0 ∧ l.getD 0 0 % p = 0)) ∧
        (∃ p ∈ Finset.Icc 2 (l.getD 1 0), c % p = 0 ∧ l.getD 1 0 % p = 0)) →
      (∀ m ∈ Finset.Ico 1 c, ¬ (m ∉ l ∧
        (∀ p ∈ Finset.Icc 2 (l.getD 0 0), ¬ (m % p = 0 ∧ l.getD 0 0 % p = 0)) ∧
        (∃ p ∈ Finset.Icc 2 (l.getD 1 0), m % p = 0 ∧ l.getD 1 0 % p = 0))) →
      next l = c := by
    intro l c ha hd hc hmin
    have hc' : 0 < c ∧ c ∉ l ∧ Nat.gcd c (l.getD 0 0) = 1 ∧ 1 < Nat.gcd c (l.getD 1 0) :=
      ⟨hc.1, hc.2.1, (hcop_iff c _ ha).mpr hc.2.2.1, (hncop_iff c _ hd).mpr hc.2.2.2⟩
    apply le_antisymm
    · exact Nat.sInf_le hc'
    · apply le_csInf ⟨c, hc'⟩
      intro m hm
      by_contra! hlt
      exact hmin m (Finset.mem_Ico.mpr ⟨hm.1, hlt⟩)
        ⟨hm.2.1, (hcop_iff m _ ha).mp hm.2.2.1, (hncop_iff m _ hd).mp hm.2.2.2⟩
  have hstep : ∀ j ∈ Finset.range 40,
      let l := (pref.take (j + 3)).reverse
      let c := pref.getD (j + 3) 0
      0 < l.getD 0 0 ∧ 0 < l.getD 1 0 ∧
      (0 < c ∧ c ∉ l ∧
        (∀ p ∈ Finset.Icc 2 (l.getD 0 0), ¬ (c % p = 0 ∧ l.getD 0 0 % p = 0)) ∧
        (∃ p ∈ Finset.Icc 2 (l.getD 1 0), c % p = 0 ∧ l.getD 1 0 % p = 0)) ∧
      (∀ m ∈ Finset.Ico 1 c, ¬ (m ∉ l ∧
        (∀ p ∈ Finset.Icc 2 (l.getD 0 0), ¬ (m % p = 0 ∧ l.getD 0 0 % p = 0)) ∧
        (∃ p ∈ Finset.Icc 2 (l.getD 1 0), m % p = 0 ∧ l.getD 1 0 % p = 0))) :=
    set_option maxRecDepth 4096 in by decide +kernel
  have hcons : ∀ j < 40,
      pref.getD (j + 3) 0 :: (pref.take (j + 3)).reverse = (pref.take (j + 4)).reverse := by
    decide
  have hterms : ∀ j ≤ 40, terms j = (pref.take (j + 3)).reverse := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj40 : j < 40 := by omega
      have hs := hstep j (Finset.mem_range.mpr hj40)
      rw [terms, ih (by omega), hnext _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, hcons j hj40]
  have hlen : ∀ j, (terms j).length = j + 3 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [terms, ih]
  have hrev_getD : ∀ j k i, i < j + 3 →
      (terms (j + k)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
    intro j k i hi
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, terms, List.reverse_cons,
        List.getD_append _ _ _ _ (by rw [List.length_reverse, hlen]; omega), ih]
  have hy_pref : ∀ i, 1 ≤ i → i ≤ 43 → y i = pref.getD (i - 1) 0 := by
    intro i hi1 hi43
    rw [y, if_neg (by omega)]
    have h40 : (terms 40).reverse.getD (i - 1) 0 = pref.getD (i - 1) 0 := by
      rw [hterms 40 le_rfl, List.reverse_reverse]
      have htake : pref.take (40 + 3) = pref := by decide
      rw [htake]
    by_cases hi : i ≤ 40
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      have heq := hrev_getD i k (i - 1) (by omega)
      rw [← hk] at heq
      exact heq.symm.trans h40
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 40 ≤ i by omega)
      have heq := hrev_getD 40 k (i - 1) (by omega)
      rw [← hk] at heq
      exact heq.trans h40
  have hpref_cov : ∀ m ∈ Finset.Icc 1 19,
      ∃ i ∈ Finset.Icc 1 43, 19 * i ≤ 43 * m ∧ pref.getD (i - 1) 0 = m := by
    decide
  have h_entry : ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ y i = m := by
    intro m hm
    by_cases hm19 : m ≤ 19
    · obtain ⟨i, hi, hle, heq⟩ := hpref_cov m (Finset.mem_Icc.mpr ⟨hm, hm19⟩)
      rw [Finset.mem_Icc] at hi
      exact ⟨i, hi.1, hle, (hy_pref i hi.1 hi.2).trans heq⟩
    · have hmgt : 19 < m := by omega
      rcases Nat.even_or_odd m with he | ho
      · exact h1 m hmgt he
      · by_cases hp : m.Prime
        · exact h3 m hmgt hp
        · exact h2 m hmgt ho hp
  intro n hn
  have hmem : 43 * n / 19 ∈ {k : ℕ | ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y j = i} := by
    intro i hi hin
    obtain ⟨j, hj1, hjle, hjy⟩ := h_entry i hi
    exact ⟨j, hj1, by omega, hjy⟩
  have hle : b n ≤ 43 * n / 19 := Nat.sInf_le hmem
  omega

end OMA.R_oeis_a249943_R1_H2_R1
