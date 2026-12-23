import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ B : ℕ, ∃ p : ℕ, B < p ∧
    (∀ i < k, (p + i * k.factorial).Prime)

def H2 : Prop :=
  ∀ (k : ℕ) (L : List (ℕ × ℕ)) (q j : ℕ),
    11 ≤ k → q.Prime → j < q →
    (∀ c ∈ L, c.1.Prime ∧ c.1 < q) →
    (∀ i < k, ¬ q ∣ (q - j + i * k.factorial)) →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      (∀ i < k, (p + i * k.factorial).Prime)) →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      q ∣ (p + j) ∧ (∀ i < k, (p + i * k.factorial).Prime)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  let d := k.factorial
  have hcover : ∀ N : ℕ, N ≤ (k - 1) * d →
      ∃ (L : List (ℕ × ℕ)) (T : ℕ),
        (∀ c ∈ L, c.1.Prime ∧ c.1 ≤ T) ∧
        (∀ j < N, ¬ d ∣ j → ∃ q : ℕ, (q, j) ∈ L) ∧
        (∀ B : ℕ, ∃ p : ℕ, B < p ∧
          (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
          (∀ i < k, (p + i * d).Prime)) := by
    intro N
    induction N with
    | zero =>
        intro _
        refine ⟨[], 0, ?_, ?_, ?_⟩
        · simp
        · intro j hj
          omega
        · intro B
          obtain ⟨p, hpB, hp⟩ := h1 k hk B
          exact ⟨p, hpB, by simp, hp⟩
    | succ N ih =>
        intro hN
        obtain ⟨L, T, hbound, hcovered, hunbounded⟩ := ih (by omega)
        by_cases hNdiv : d ∣ N
        · refine ⟨L, T, hbound, ?_, hunbounded⟩
          intro j hj hjdiv
          have hjne : j ≠ N := by
            rintro rfl
            exact hjdiv hNdiv
          exact hcovered j (by omega) hjdiv
        · obtain ⟨q, hqLarge, hqPrime⟩ :=
            Nat.exists_infinite_primes ((k - 1) * d + T + 1)
          have hspan : (k - 1) * d < q := by omega
          have hTq : T < q := by omega
          have hNq : N < q := by omega
          have hfresh : ∀ c ∈ L, c.1.Prime ∧ c.1 < q := by
            intro c hc
            obtain ⟨hcPrime, hcT⟩ := hbound c hc
            exact ⟨hcPrime, by omega⟩
          have hlocal : ∀ i < k, ¬ q ∣ (q - N + i * d) := by
            intro i hi
            have hiSpan : i * d ≤ (k - 1) * d :=
              Nat.mul_le_mul_right d (by omega)
            have hiNe : i * d ≠ N := by
              intro he
              apply hNdiv
              exact ⟨i, by simpa only [Nat.mul_comm d i] using he.symm⟩
            rintro ⟨t, ht⟩
            have htNe : t ≠ 0 := by
              intro he
              rw [he, Nat.mul_zero] at ht
              omega
            have htLt : t < 2 := by
              by_contra! htGe
              have hmul := Nat.mul_le_mul_left q htGe
              rw [mul_two] at hmul
              omega
            have htOne : t = 1 := by omega
            rw [htOne, Nat.mul_one] at ht
            omega
          have hlift := h2 k L q N hk hqPrime hNq hfresh hlocal hunbounded
          refine ⟨(q, N) :: L, q, ?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨hqPrime, le_rfl⟩
            · obtain ⟨hcPrime, hcT⟩ := hbound c hc
              exact ⟨hcPrime, by omega⟩
          · intro j hj hjdiv
            by_cases he : j = N
            · subst j
              exact ⟨q, by simp⟩
            · obtain ⟨r, hr⟩ := hcovered j (by omega) hjdiv
              exact ⟨r, List.mem_cons.mpr (Or.inr hr)⟩
          · intro B
            obtain ⟨p, hpB, hold, hnew, hp⟩ := hlift B
            refine ⟨p, hpB, ?_, hp⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hnew
            · exact hold c hc
  obtain ⟨L, T, hbound, hcovered, hunbounded⟩ := hcover ((k - 1) * d) le_rfl
  obtain ⟨p, hpT, hdiv, hp⟩ := hunbounded T
  refine ⟨p, d, Nat.factorial_pos k, hp, ?_⟩
  intro n hn m hleft hright hm
  let j := m - p
  have hpj : p + j = m := by
    dsimp [j]
    omega
  have hjLeft : n * d < j := by omega
  have hjRight : j < (n + 1) * d := by omega
  have hlast : (n + 1) * d ≤ (k - 1) * d :=
    Nat.mul_le_mul_right d (by omega)
  have hjdiv : ¬ d ∣ j := by
    rintro ⟨t, ht⟩
    rw [Nat.mul_comm d t] at ht
    by_cases htn : t ≤ n
    · have hmul := Nat.mul_le_mul_right d htn
      omega
    · have htGe : n + 1 ≤ t := by omega
      have hmul := Nat.mul_le_mul_right d htGe
      omega
  obtain ⟨q, hqMem⟩ := hcovered j (by omega) hjdiv
  obtain ⟨hqPrime, hqT⟩ := hbound (q, j) hqMem
  have hqm : q ∣ m := by
    simpa only [hpj] using hdiv (q, j) hqMem
  have hqTwo := hqPrime.two_le
  rcases (Nat.dvd_prime hm).mp hqm with he | he <;> omega

end OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1
