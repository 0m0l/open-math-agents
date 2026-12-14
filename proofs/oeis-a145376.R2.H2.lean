import OMAReductions.R_oeis_a145376_R2
import Mathlib

/-! Every admissible prime lies above the lower edge of the window: a triangular gap at qP
comes from a factorisation 2qP = (k-j)(k+j+1) with j(j+1) < 2k, and when P > 2q+2 only the
factor pair (2q, P) is compatible with that inequality. -/

namespace A145376Window
open OMA.S_oeis_a145376

theorem two_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

theorem tri_lt {m k : ℕ} (h : m < k) : m * (m + 1) / 2 < k * (k + 1) / 2 := by
  have h1 := two_tri m
  have h2 := two_tri k
  have h3 : m * (m + 1) < k * (k + 1) := Nat.mul_lt_mul'' h (by omega)
  omega

theorem triCeil_eq (x k : ℕ) (h1 : x ≤ k * (k + 1) / 2) (h2 : ∀ m < k, m * (m + 1) / 2 < x) :
    triCeil x = k * (k + 1) / 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨⟨k, rfl⟩, h1⟩
  · apply le_csInf (⟨k * (k + 1) / 2, ⟨k, rfl⟩, h1⟩ : {t : ℕ | IsTriangular t ∧ x ≤ t}.Nonempty)
    rintro t ⟨⟨m, rfl⟩, ht⟩
    by_contra hlt
    rcases lt_or_ge m k with hm | hm
    · have := h2 m hm
      omega
    · rcases eq_or_lt_of_le hm with e | e
      · subst e; omega
      · have := tri_lt e
        omega

theorem triCeil_spec (x : ℕ) : ∃ k, triCeil x = k * (k + 1) / 2 ∧ x ≤ k * (k + 1) / 2 ∧
    ∀ m < k, m * (m + 1) / 2 < x := by
  have hne : {t : ℕ | IsTriangular t ∧ x ≤ t}.Nonempty := by
    refine ⟨x * (x + 1) / 2, ⟨x, rfl⟩, ?_⟩
    have := two_tri x
    have h3 : x ≤ x * x := Nat.le_mul_self x
    have h4 : x * (x + 1) = x * x + x := by ring
    omega
  obtain ⟨⟨k, hk⟩, hx⟩ := Nat.sInf_mem hne
  refine ⟨k, hk, hk ▸ hx, ?_⟩
  intro m hm
  by_contra hge
  have hle : triCeil x ≤ m * (m + 1) / 2 := Nat.sInf_le ⟨⟨m, rfl⟩, by omega⟩
  have := tri_lt hm
  change sInf _ = _ at hk
  unfold triCeil at hle
  omega

end A145376Window

namespace A145376Window
open OMA.S_oeis_a145376

theorem tri_of_window (x k j : ℕ) (hk : k * (k + 1) = 2 * x + j * (j + 1))
    (hj : j * (j + 1) < 2 * k) : IsTriangular (triCeil x - x) := by
  have tk := two_tri k
  have tj := two_tri j
  have hx : x ≤ k * (k + 1) / 2 := by omega
  rw [triCeil_eq x k hx]
  · refine ⟨j, ?_⟩
    omega
  · intro m hm
    have tm := two_tri m
    have hmk : m + 1 ≤ k := hm
    have h2 : m * (m + 1) + 2 * k ≤ k * (k + 1) := by nlinarith
    omega

theorem window_of_tri (x : ℕ) (hx : 0 < x) (h : IsTriangular (triCeil x - x)) :
    ∃ k j, k * (k + 1) = 2 * x + j * (j + 1) ∧ j * (j + 1) < 2 * k := by
  obtain ⟨k, hk, hle, hmin⟩ := triCeil_spec x
  obtain ⟨j, hj⟩ := h
  rw [hk] at hj
  have tk := two_tri k
  have tj := two_tri j
  refine ⟨k, j, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp at hle
    omega
  · have hm := hmin (k - 1) (by omega)
    have tm := two_tri (k - 1)
    have e : (k - 1) * (k - 1 + 1) + 2 * k = k * (k + 1) := by
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega

end A145376Window

open OMA.S_oeis_a145376 A145376Window

theorem OMA.solution : OMA.R_oeis_a145376_R2.H2 := by
  intro P q hP hP3 hq htri
  have hq2 := hq.two_le
  obtain ⟨k, j, hk, hj⟩ := window_of_tri (q * P) (by positivity) htri
  rcases le_or_gt P (2 * q + 2) with hsmall | hbig
  · rw [Nat.sub_eq_zero_of_le hsmall]; omega
  have hjk : j < k := by
    by_contra h
    push Not at h
    have : k * (k + 1) ≤ j * (j + 1) := Nat.mul_le_mul h (by omega)
    have : 0 < q * P := by positivity
    omega
  obtain ⟨a, rfl⟩ : ∃ a, k = j + a := ⟨k - j, by omega⟩
  have hab : a * (2 * j + a + 1) = 2 * q * P := by
    have : (j + a) * (j + a + 1) = a * (2 * j + a + 1) + j * (j + 1) := by ring
    rw [this] at hk
    rw [mul_assoc]; omega
  have hdvd : P ∣ a * (2 * j + a + 1) := hab ▸ Dvd.intro_left _ rfl
  rcases (Nat.Prime.dvd_mul hP).1 hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- P divides the smaller factor: impossible
    exfalso
    subst hc
    have hc' : c * (2 * j + P * c + 1) = 2 * q := by
      have hP0 : 0 < P := by omega
      apply Nat.eq_of_mul_eq_mul_left hP0
      calc P * (c * (2 * j + P * c + 1)) = P * c * (2 * j + P * c + 1) := by ring
        _ = 2 * q * P := hab
        _ = P * (2 * q) := by ring
    rcases Nat.eq_zero_or_pos c with h0 | hcpos
    · subst h0; simp at hc'; omega
    · have : 2 * j + P * c + 1 ≤ 2 * q := by
        calc 2 * j + P * c + 1 ≤ c * (2 * j + P * c + 1) := Nat.le_mul_of_pos_left _ hcpos
          _ = 2 * q := hc'
      nlinarith
  · have hac : a * c = 2 * q := by
      have hP0 : 0 < P := by omega
      apply Nat.eq_of_mul_eq_mul_left hP0
      rw [hc] at hab
      linarith [hab]
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · interval_cases c
      · simp at hac; omega
      · simp at hac hc
        subst hac
        have hjj : j * j < j + 4 * q := by nlinarith
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have e : P - (2 * q + 2) = 2 * i + 1 := by omega
        rw [e]
        nlinarith
    · exfalso
      have ha : a ≤ q := by nlinarith
      have hb : 2 * P ≤ 2 * j + a + 1 := by rw [hc]; have := Nat.mul_le_mul_left P hc2; linarith
      nlinarith
