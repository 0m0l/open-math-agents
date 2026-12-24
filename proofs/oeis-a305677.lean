import OMAStatements.S_oeis_a305677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a305677.main := by
  intro n hn
  unfold OMA.S_oeis_a305677.a
  rw [Finset.card_pos]
  obtain ⟨s, m, hsm, hs⟩ := Nat.sq_mul_squarefree n
  subst hsm
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn
    · exact h
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hn
    · exact h
  rcases Nat.lt_or_ge 1 s with hs2 | hs2
  swap
  · have h1 : s = 1 := le_antisymm hs2 hs1
    subst h1
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.empty_mem_powerset _, ?_⟩
    rw [Finset.prod_empty, mul_one, mul_one]
    exact ⟨m, by ring⟩
  · have key : ∀ k, m ^ 2 * s < k → IsSquare (k * (m ^ 2 * s)) → s * (m + 1) ^ 2 ≤ k := by
      rintro k hk ⟨r, hr⟩
      have h1 : m ^ 2 ∣ r ^ 2 := ⟨k * s, by rw [sq r, ← hr]; ring⟩
      have h2 : m ∣ r := (Nat.pow_dvd_pow_iff (by norm_num)).mp h1
      obtain ⟨q, rfl⟩ := h2
      have h3 : k * s = q ^ 2 := by
        have h : m ^ 2 * (k * s) = m ^ 2 * q ^ 2 := by
          calc m ^ 2 * (k * s) = k * (m ^ 2 * s) := by ring
            _ = m * q * (m * q) := hr
            _ = m ^ 2 * q ^ 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      have h4 : s ∣ q := (hs.dvd_pow_iff_dvd (n := 2) (by norm_num)).mp ⟨k, by rw [← h3]; ring⟩
      obtain ⟨j, rfl⟩ := h4
      have h5 : k = s * j ^ 2 := by
        have h : s * k = s * (s * j ^ 2) := by
          calc s * k = k * s := by ring
            _ = (s * j) ^ 2 := h3
            _ = s * (s * j ^ 2) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) h
      subst h5
      have h6 : m < j := by
        by_contra h
        rw [not_lt] at h
        have h7 : j ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h 2
        have h8 : s * j ^ 2 ≤ s * m ^ 2 := Nat.mul_le_mul_left _ h7
        have h9 : s * m ^ 2 = m ^ 2 * s := by ring
        omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 2)
    have hne : {k : ℕ | m ^ 2 * s < k ∧ IsSquare (k * (m ^ 2 * s))}.Nonempty := by
      refine ⟨s * (m + 1) ^ 2, ?_, ⟨s * m * (m + 1), by ring⟩⟩
      have e1 : s * (m + 1) ^ 2 = m ^ 2 * s + (2 * (s * m) + s) := by ring
      show m ^ 2 * s < s * (m + 1) ^ 2
      omega
    have hA := Nat.sInf_mem hne
    have hA' : s * (m + 1) ^ 2 ≤ OMA.S_oeis_a305677.A072905 (m ^ 2 * s) := key _ hA.1 hA.2
    have hQ : 2 * m ≤ s * m := Nat.mul_le_mul_right m hs2
    have e0 : s * (m + 1) ^ 2 = m ^ 2 * s + (2 * (s * m) + s) := by ring
    have e1 : m * (s * m + 1) = m ^ 2 * s + m := by ring
    have e2 : s * m * (m + 1) = m ^ 2 * s + s * m := by ring
    have e3 : (m + 1) * (s * m + 1) = m ^ 2 * s + (s * m + m + 1) := by ring
    refine ⟨{m * (s * m + 1), s * m * (m + 1), (m + 1) * (s * m + 1)}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Ioo]
      rcases hx with rfl | rfl | rfl <;> constructor <;> omega
    · have d1 : m * (s * m + 1) ≠ s * m * (m + 1) := by omega
      have d2 : m * (s * m + 1) ≠ (m + 1) * (s * m + 1) := by omega
      have d3 : s * m * (m + 1) ≠ (m + 1) * (s * m + 1) := by omega
      rw [Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => h.elim d1 d2), Finset.prod_insert (by
        simp only [Finset.mem_singleton]
        exact d3), Finset.prod_singleton]
      exact ⟨m ^ 2 * s * (m + 1) * (s * m + 1), by ring⟩
