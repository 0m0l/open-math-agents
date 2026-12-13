import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Quadratic-residue constraints on the terminal prime of a one-edge chain -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1_H1_R1

open Finset
open scoped BigOperators

private theorem pow_eq_neg_one_mod {r a : ℕ} (hd : r ∣ 2^a+1) :
    (2 : ZMod r)^a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).2 hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem prime_factor_two_pow_add_one_not_seven {r a : ℕ} (hr : r.Prime)
    (hd : r ∣ 2^a+1) : r % 8 ≠ 7 := by
  let : Fact r.Prime := ⟨hr⟩
  intro hseven
  have hs := (ZMod.exists_sq_eq_two_iff (p := r) (by omega)).2 (Or.inr hseven)
  have hp := hs.pow a
  rw [pow_eq_neg_one_mod hd] at hp
  exact ZMod.exists_sq_eq_neg_one_iff.mp hp (by omega)

private theorem prime_factor_two_pow_add_one_odd {r a : ℕ} (hr : r.Prime)
    (hd : r ∣ 2^a+1) (hthree : r % 4 = 3) : Odd a := by
  let : Fact r.Prime := ⟨hr⟩
  rcases Nat.even_or_odd a with ha | ha
  · rcases ha with ⟨u, hu⟩
    have hs : IsSquare ((2 : ZMod r)^a) := ⟨2^u, by rw [hu, pow_add]⟩
    rw [pow_eq_neg_one_mod hd] at hs
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hs hthree).elim
  · exact ha

private def GroupBound (accept : ℕ → ℕ → Prop) : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
      u * (∏ x ∈ S, (1+x)) = (2*b)*(∏ x ∈ S, x) →
      ∀ p ∈ S, ∀ (k : ℕ) (ms : List ℕ),
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p →
        3 ≤ k → Odd k → 2^k = 1+p →
        ms.length = 1 →
        (∀ m ∈ ms, 2 ≤ m ∧ Even m) → (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) →
        (ms.foldr (fun m v : ℕ => m*v-1) p) ∣ 2^a+1 →
        ms.length ≤ (ms.map (fun m : ℕ => m.factorization 2)).sum →
        k + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 →
        2*k + (ms.map (fun m : ℕ => m.factorization 2)).sum - 1 ≤ a → accept a ms.head! → k ≤ V

/-- A multiplier congruent to four modulo eight forces the binary exponent to be odd. -/
def H1 : Prop := GroupBound (fun a m => m % 8 = 4 ∧ Odd a)

/-- Every other remaining multiplier is twice an odd integer. -/
def H2 : Prop := GroupBound (fun _ m => m % 4 = 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1.H1 := by
  intro four two c hc hsupp hcard
  obtain ⟨v₁, hv₁⟩ := four c hc hsupp hcard
  obtain ⟨v₂, hv₂⟩ := two c hc hsupp hcard
  refine ⟨max v₁ v₂, ?_⟩
  intro a S b u ha hs hsub hprime hprod p hp k ms hcore hk hodd hmersen hlen hmult htail hd hcount hval hbudget
  obtain ⟨m, rfl⟩ : ∃ m, ms = [m] := by
    cases ms with
    | nil => simp at hlen
    | cons m tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      exact ⟨m, by rw [ht]⟩
  have hm := hmult m (by simp)
  have hrmem : m*p-1 ∈ S := by simpa using htail [m] (by simp)
  have hrprime := (hprime (m*p-1) hrmem).1
  have hdvd : m*p-1 ∣ 2^a+1 := by simpa using hd
  have hpmod : p % 8 = 7 := by
    have h8 : 8 ∣ 2^k := by exact pow_dvd_pow 2 hk
    rw [hmersen, Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h8
    omega
  have hmp : 0 < m*p := Nat.mul_pos (by omega) (by omega)
  have residue : ((m*p-1) + 1) % 8 = (m % 8 * 7) % 8 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mul_mod, hpmod]
  have hne : m % 8 ≠ 0 := by
    intro h
    have hr7 : (m*p-1) % 8 = 7 := by
      rw [Nat.add_mod, h] at residue
      omega
    exact prime_factor_two_pow_add_one_not_seven hrprime hdvd hr7
  by_cases hfour : m % 8 = 4
  · have hr3 : (m*p-1) % 4 = 3 := by
      rw [Nat.add_mod, hfour] at residue
      omega
    have aodd := prime_factor_two_pow_add_one_odd hrprime hdvd hr3
    exact (hv₁ a S ha hs hsub hprime hprod p hp k [m] hcore hk hodd hmersen hlen
      hmult htail hd hcount hval hbudget ⟨hfour, aodd⟩).trans (le_max_left _ _)
  · have hm2 : m % 4 = 2 := by
      rcases hm.2 with ⟨q, hq⟩
      omega
    exact (hv₂ a S ha hs hsub hprime hprod p hp k [m] hcore hk hodd hmersen hlen
      hmult htail hd hcount hval hbudget hm2).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R1_H1_R1
