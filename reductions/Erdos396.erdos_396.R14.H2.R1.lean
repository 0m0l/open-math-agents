import OMAReductions.R_Erdos396_erdos_396_R14

namespace OMA.R_Erdos396_erdos_396_R14_H2_R1

open Finset

/-- The one-carry direction of Kummer's theorem. -/
def H1 : Prop :=
  ∀ p x : ℕ, p.Prime → (∃ a : ℕ, p ^ a ≤ 2 * (x % (p ^ a))) → p ∣ Nat.centralBinom x

/-- Small primes on just one linear form. The cutoff exponent can be made
arbitrarily small to suppress the tail of the carry-free digit counts. -/
def H2 : Prop :=
  ∀ k B L : ℕ, 2 * k + 2 ≤ B → 0 < L →
    ∃ d N : ℕ, 2 ≤ d ∧ ∀ T : ℕ, N ≤ T → ∀ i : ℕ, i ≤ k →
      ∃ E : Finset ℕ, L * E.card ≤ T ∧
        ∀ t ∈ range T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ^ d ≤ T →
          let x := (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) * (t + 1) - 1 - i
          p ∣ x → ∃ a : ℕ, p ^ a ≤ 2 * ((x / p) % (p ^ a))

/-- Uniform positive density for the simultaneous large-prime conditions.
For each fixed d only boundedly many distinct primes above T^(1/d)
can occur per shift. The density denominator is independent of d. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2 * k + 2 ≤ B →
    ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ, ∃ T : ℕ, N ≤ T ∧
      ∃ S : Finset ℕ, S ⊆ range T ∧ T ≤ D * S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → B < p → T < p ^ d →
          let x := (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) * (t + 1) - 1 - i
          p ∣ x → ∃ a : ℕ, p ^ a ≤ 2 * ((x / p) % (p ^ a))

lemma sqrt_budget (M T B : ℕ) (ht : B ^ 2 * M < T) :
    B * Nat.sqrt (M * T) < T := by
  have hs := Nat.sqrt_le (M * T)
  have h : (B * Nat.sqrt (M * T)) ^ 2 < T ^ 2 := by
    rw [mul_pow, sq T]
    calc
      _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ (by simpa [sq] using hs)
      _ = B ^ 2 * M * T := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ht (by omega)
  exact lt_of_not_ge fun hn => (not_le_of_gt h) (Nat.pow_le_pow_left hn 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R14.H2 := by
  intro kum small large k
  obtain ⟨D, hD, hdens⟩ := large k
  let B := 4 * D * (k + 1)
  have hb : 2 * k + 2 ≤ B := by
    unfold B
    nlinarith
  refine ⟨B, hb, ?_⟩
  obtain ⟨d, N, hd, hsmall⟩ := small k B B hb (by omega)
  obtain ⟨T, ht, S, hS, hsize, hlarge⟩ :=
    hdens B hb d hd (N + B ^ 2 * (∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) + B + 1)
  choose E hE hgood using fun i : Fin (k + 1) => hsmall T (by omega) i.val (by omega)
  let U := univ.biUnion E
  have hu : B * U.card ≤ (k + 1) * T := by
    calc
      _ ≤ B * ∑ i, (E i).card := Nat.mul_le_mul_left _ (card_biUnion_le)
      _ = ∑ i, B * (E i).card := by rw [mul_sum]
      _ ≤ ∑ _i : Fin (k + 1), T := sum_le_sum fun i _ => hE i
      _ = _ := by simp
  have he : 4 * D * U.card ≤ T := by
    rw [show B * U.card = (k+1) * (4 * D * U.card) by unfold B; ring] at hu
    exact Nat.le_of_mul_le_mul_left hu (by omega)
  refine ⟨T, S \ U, (sdiff_subset.trans hS), ?_, ?_⟩
  · have hs := sqrt_budget ((∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1))) T B (by omega)
    have hv := Nat.mul_div_le T B
    have hw : B * (T / B + Nat.sqrt ((∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) * T) + 1) < 3 * T := by
      rw [mul_add, mul_add, mul_one]
      have hbt : B < T := by omega
      have hvv : B * (T / B) ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T B
      omega
    have hc : S.card ≤ (S \ U).card + U.card := by
      exact card_le_card_sdiff_add_card
    apply Nat.lt_of_mul_lt_mul_left (a := 4 * D)
    change 4 * D * ((k + 1) * (T / B + Nat.sqrt ((∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)) * T) + 1)) < _
    rw [← mul_assoc]
    change B * _ < 4 * D * (S \ U).card
    have hh := Nat.mul_le_mul_left (4 * D) hc
    rw [mul_add] at hh
    have h4 : 4 * T ≤ 4 * D * S.card := by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hsize
    omega
  · intro t ht' p hp hbp
    obtain ⟨htS, htU⟩ := mem_sdiff.mp ht'
    intro n i hi hx
    apply kum p _ hp
    by_cases h : p ^ d ≤ T
    · have hout : t ∉ E ⟨i, by omega⟩ := fun hm =>
        htU (mem_biUnion.mpr ⟨⟨i, by omega⟩, mem_univ _, hm⟩)
      exact hgood ⟨i, by omega⟩ t (hS htS) hout p hp hbp h hx
    · exact hlarge t htS i hi p hp hbp (by omega) hx

end OMA.R_Erdos396_erdos_396_R14_H2_R1
