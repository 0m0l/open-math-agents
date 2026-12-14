import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀,
      let n := fun u : ℕ => B.factorial ^ (k + 1) * (u + 1) - 1
      let A := (range T).filter fun u =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
          p ^ 2 ≤ 2 * (n u - i)
      T < C * A.card

def H2 : Prop :=
  ∀ k C : ℕ, 2 ≤ k → 2 ≤ C →
    ∃ D : ℕ, 1 ≤ D ∧ ∃ B₁ : ℕ,
      ∀ B ≥ max B₁ (k + 1), ∃ T₁ : ℕ, ∀ T ≥ T₁,
        let n := fun u : ℕ => B.factorial ^ (k + 1) * (u + 1) - 1
        let A := (range T).filter fun u =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
            p ^ 2 ≤ 2 * (n u - i)
        T < C * A.card →
          ∃ S : Finset ℕ, S ⊆ A ∧ A.card ≤ D * S.card ∧
            ∀ u ∈ S, ∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n u →
              ∀ i ≤ k, p ∣ n u - i → ∃ r : ℕ, p ≤ 2 * (n u / p ^ r % p)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 K
  obtain ⟨k, hk, C, hC, hsmooth⟩ := h1 K
  have hk₂ : 2 ≤ k := (le_max_right K 2).trans hk
  obtain ⟨D, hD, B₁, hretain⟩ := h2 k C hk₂ hC
  have hCD : 2 ≤ C * D :=
    hC.trans (by simpa using Nat.mul_le_mul_left C hD)
  refine ⟨k, hk, C * D, hCD, ?_⟩
  intro B₀
  obtain ⟨B, hB, hscale⟩ := hsmooth (max B₀ B₁)
  have hBboth : max B₀ B₁ ≤ B := (le_max_left _ _).trans hB
  have hBk : k + 1 ≤ B := (le_max_right _ _).trans hB
  have hB₀ : max B₀ (k + 1) ≤ B :=
    max_le_iff.mpr ⟨(le_max_left B₀ B₁).trans hBboth, hBk⟩
  have hB₁ : max B₁ (k + 1) ≤ B :=
    max_le_iff.mpr ⟨(le_max_right B₀ B₁).trans hBboth, hBk⟩
  obtain ⟨T₁, hretain⟩ := hretain B hB₁
  refine ⟨B, hB₀, ?_⟩
  intro T₀
  obtain ⟨T, hT, hdense⟩ := hscale (max T₀ T₁)
  let n := fun u : ℕ => B.factorial ^ (k + 1) * (u + 1) - 1
  let A := (range T).filter fun u =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
      p ^ 2 ≤ 2 * (n u - i)
  have hmem (u : ℕ) : u ∈ A ↔ u ∈ range T ∧
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
        p ^ 2 ≤ 2 * (n u - i)) := by
    simp only [A, Finset.mem_filter]
  have hA : T < C * A.card := hdense
  obtain ⟨S, hSA, hcount, hsmall⟩ :=
    hretain T ((le_max_right T₀ T₁).trans hT) hA
  have hsubset : S ⊆ A := hSA
  refine ⟨T, (le_max_left T₀ T₁).trans hT, S, ?_, ?_, ?_⟩
  · intro u hu
    exact ((hmem u).mp (hsubset hu)).1
  · calc
      T < C * A.card := hA
      _ ≤ C * (D * S.card) := Nat.mul_le_mul_left C hcount
      _ = (C * D) * S.card := (Nat.mul_assoc C D S.card).symm
  · intro u hu
    change ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n u - i →
      ∃ r : ℕ, p ≤ 2 * (n u / p ^ r % p)
    intro p hp hBp i hi hdivides
    by_cases hs : p ^ 2 ≤ n u
    · exact hsmall u hu p hp hBp hs i hi hdivides
    · have hbound := ((hmem u).mp (hsubset hu)).2 p hp hBp i hi hdivides
      obtain ⟨q, hq⟩ := hdivides
      have hmul : p * p ≤ p * (2 * q) := by
        calc
          p * p = p ^ 2 := (pow_two p).symm
          _ ≤ 2 * (n u - i) := hbound
          _ = p * (2 * q) := by rw [hq, Nat.mul_left_comm]
      have hpq : p ≤ 2 * q := by
        apply le_of_not_gt
        intro hlt
        exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
      have hqle : q ≤ n u / p := by
        apply (Nat.le_div_iff_mul_le hp.pos).2
        calc
          q * p = n u - i := (Nat.mul_comm q p).trans hq.symm
          _ ≤ n u := Nat.sub_le _ _
      have hquot : n u / p < p := by
        apply (Nat.div_lt_iff_lt_mul hp.pos).2
        simpa only [pow_two] using (lt_of_not_ge hs)
      refine ⟨1, ?_⟩
      rw [pow_one, Nat.mod_eq_of_lt hquot]
      exact hpq.trans (Nat.mul_le_mul_left 2 hqle)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1
