import OMAReductions.R_Erdos1073_erdos_1073_R2

open Nat
open scoped Classical

namespace OMA.R_Erdos1073_erdos_1073_R2_H2_R1

/-- Elementary factorization step. Each nontrivial factor exceeds n since
otherwise it divides both n! and n! + 1. -/
def H1 : Prop :=
  ∀ u n : ℕ, u.Composite → n ! + 1 ≡ 0 [MOD u] →
    n ^ 2 < u ∧ ∃ a b : ℕ, n < a ∧ n < b ∧ 1 < a ∧ 1 < b ∧
      a * b = u ∧ a * b ∣ n ! + 1

/-- Count indices admitting a small product of two nontrivial factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ((Finset.range x).filter (fun n : ℕ => n ^ 2 < x ∧
      ∃ a b : ℕ, n < a ∧ n < b ∧ 1 < a ∧ 1 < b ∧
        a * b < x ∧ a * b ∣ n ! + 1)).card ^ k ≤ x

/-- Uniform truncated divisor bound for a single factorial increment. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ n : ℕ, n ^ 2 < x →
    ((Finset.range x).filter (fun u : ℕ => u ∣ n ! + 1)).card ^ k ≤ x

theorem main : H1 → H2 → H3 → OMA.R_Erdos1073_erdos_1073_R2.H2 := by
  intro hfac hi hd j hj
  obtain ⟨M, hm⟩ := hi (j * 2) (by omega)
  obtain ⟨N, hn⟩ := hd (j * 2) (by omega)
  refine ⟨max M N, fun x hx => ?_⟩
  specialize hm x (by omega)
  specialize hn x (by omega)
  let s := (Finset.range x).filter (fun n : ℕ => n ^ 2 < x ∧
      ∃ a b : ℕ, n < a ∧ n < b ∧ 1 < a ∧ 1 < b ∧
        a * b < x ∧ a * b ∣ n ! + 1)
  let d := fun n : ℕ => (Finset.range x).filter (fun u : ℕ => u ∣ n ! + 1)
  let t := (Finset.range x).filter (fun u : ℕ => u.Composite ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD u])
  change t.card ^ j ≤ x
  have sub : t ⊆ s.biUnion d := by
    intro u hu
    obtain ⟨hur, hc, n, he⟩ := Finset.mem_filter.mp hu
    obtain ⟨hs, a, b, ha, hb, ia, ib, eq, dv⟩ := hfac u n hc he
    subst u
    have lt := Finset.mem_range.mp hur
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ?_, hs.trans lt, a, b, ha, hb, ia, ib, lt, dv⟩,
      Finset.mem_filter.mpr ⟨hur, dv⟩⟩
    nlinarith
  rcases s.eq_empty_or_nonempty with h | h
  · have z := Finset.card_le_card sub
    simp [h] at z
    simp [z, zero_pow (show j ≠ 0 by omega)]
  obtain ⟨m, hms, hmax⟩ := Finset.exists_max_image s (fun n : ℕ => (d n).card) h
  have bound : t.card ≤ s.card * (d m).card := calc
    _ ≤ (s.biUnion d).card := Finset.card_le_card sub
    _ ≤ ∑ n ∈ s, (d n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ s, (d m).card := Finset.sum_le_sum hmax
    _ = _ := by simp
  have hh : (d m).card ^ (j * 2) ≤ x := hn m (Finset.mem_filter.mp hms).2.1
  change s.card ^ (j * 2) ≤ x at hm
  apply le_trans (Nat.pow_le_pow_left bound j)
  rw [mul_pow]
  rw [pow_mul] at hm hh
  rcases le_total (s.card ^ j) ((d m).card ^ j) with hle | hle
  · rw [sq] at hh
    exact le_trans (Nat.mul_le_mul_right _ hle) hh
  · rw [sq] at hm
    exact le_trans (Nat.mul_le_mul_left _ hle) hm

end OMA.R_Erdos1073_erdos_1073_R2_H2_R1
