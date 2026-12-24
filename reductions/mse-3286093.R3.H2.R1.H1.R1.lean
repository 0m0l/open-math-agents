import OMAReductions.R_mse_3286093_R3_H2_R1

namespace OMA.R_mse_3286093_R3_H2_R1_H1_R1

open OMA.S_mse_3286093 (L)

private lemma self_pow_strictMono {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : x ^ x < y ^ y := by
  calc x ^ x < y ^ x := Nat.pow_lt_pow_left hxy (by omega)
    _ < y ^ y := Nat.pow_lt_pow_right (by omega) hxy

private lemma self_pow_inj {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x ^ x = y ^ y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (self_pow_strictMono hx hlt).ne
  · exact heq
  · exact absurd h.symm (self_pow_strictMono hy hgt).ne

private lemma leyland_symm (m n : ℕ) : L m n = L n m := by
  unfold L
  omega

private lemma leyland_diag (a : ℕ) : L a a = 2 * a ^ a := by
  unfold L
  omega

private lemma sandwich_and_parity {a m n : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hmn : m < n)
    (heq : L a a = L m n) : m < a ∧ a < n ∧ m + 2 ≤ n ∧ m % 2 = n % 2 := by
  have hL : 2 * a ^ a = m ^ n + n ^ m := by
    rw [leyland_diag, L] at heq
    exact heq
  have hma_pow : m ^ m < a ^ a := by
    have h1 : m ^ m < m ^ n := Nat.pow_lt_pow_right (by omega) hmn
    have h2 : m ^ m < n ^ m := Nat.pow_lt_pow_left hmn (by omega)
    omega
  have han_pow : a ^ a < n ^ n := by
    have h1 : m ^ n < n ^ n := Nat.pow_lt_pow_left hmn (by omega)
    have h2 : n ^ m < n ^ n := Nat.pow_lt_pow_right (by omega) hmn
    omega
  have hma : m < a := by
    by_contra h
    have hle : a ≤ m := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · exact absurd (self_pow_strictMono (by omega) hlt) (not_lt_of_gt hma_pow)
  have han : a < n := by
    by_contra h
    have hle : n ≤ a := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · exact absurd (self_pow_strictMono (by omega) hlt) (not_lt_of_gt han_pow)
  have hpar : m % 2 = n % 2 := by
    have hm_pow : m ^ n % 2 = m % 2 := by
      have hpos : 0 < n := by omega
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hd : 2 ∣ m ^ n := dvd_pow (⟨k, by omega⟩ : 2 ∣ m) hpos.ne'
        omega
      · have ho : Odd (m ^ n) := Odd.pow ⟨k, hk⟩
        rcases ho with ⟨t, ht⟩
        omega
    have hn_pow : n ^ m % 2 = n % 2 := by
      have hpos : 0 < m := by omega
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hd : 2 ∣ n ^ m := dvd_pow (⟨k, by omega⟩ : 2 ∣ n) hpos.ne'
        omega
      · have ho : Odd (n ^ m) := Odd.pow ⟨k, hk⟩
        rcases ho with ⟨t, ht⟩
        omega
    omega
  exact ⟨hma, han, by omega, hpar⟩

/-- Even case of the diagonal Leyland equation `2 * a ^ a = m ^ n + n ^ m` with `m < a < n`, `m + 2 ≤ n`. -/
def H1 : Prop :=
  ∀ a m n : ℕ, 2 ≤ m → Even m → Even n → m < a → a < n → m + 2 ≤ n →
    2 ^ 30 ≤ L a a → L a a ≠ L m n

/-- Odd case of the diagonal Leyland equation `2 * a ^ a = m ^ n + n ^ m` with `m < a < n`, `m + 2 ≤ n`. -/
def H2 : Prop :=
  ∀ a m n : ℕ, 3 ≤ m → Odd m → Odd n → m < a → a < n → m + 2 ≤ n →
    2 ^ 30 ≤ L a a → L a a ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R3_H2_R1.H1 := by
  intro h1 h2 a m n ha hm hn hbig heq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso
    obtain ⟨hma, han, hgap, hpar⟩ := sandwich_and_parity ha hm hlt heq
    rcases Nat.even_or_odd m with hme | hmo
    · have hne : Even n := Nat.even_iff.mpr (by have := Nat.even_iff.mp hme; omega)
      exact h1 a m n hm hme hne hma han hgap hbig heq
    · have hno : Odd n := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hmo; omega)
      exact h2 a m n (by have := Nat.odd_iff.mp hmo; omega) hmo hno hma han hgap hbig heq
  · have hEqPow : a ^ a = m ^ m := by
      have : 2 * a ^ a = 2 * m ^ m := by simpa [leyland_diag] using heq
      omega
    have ham : a = m := self_pow_inj (by omega) (by omega) hEqPow
    exact ⟨ham, ham⟩
  · exfalso
    have heq' : L a a = L n m := heq.trans (leyland_symm m n)
    obtain ⟨hna, ham, hgap, hpar⟩ := sandwich_and_parity ha hn hgt heq'
    rcases Nat.even_or_odd n with hne | hno
    · have hme : Even m := Nat.even_iff.mpr (by have := Nat.even_iff.mp hne; omega)
      exact h1 a n m hn hne hme hna ham hgap hbig heq'
    · have hmo : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hno; omega)
      exact h2 a n m (by have := Nat.odd_iff.mp hno; omega) hno hmo hna ham hgap hbig heq'

end OMA.R_mse_3286093_R3_H2_R1_H1_R1
