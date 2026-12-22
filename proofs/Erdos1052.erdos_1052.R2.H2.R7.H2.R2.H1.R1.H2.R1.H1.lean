import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1
import Mathlib

namespace E1052R7H2R1H1
open Relation

def R : ℕ × ℕ × ℚ → ℕ × ℕ × ℚ → Prop := fun a b => ∃ p : ℕ,
  p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 ∧ (a.2.1 = 0 ∨ p < a.2.1) ∧ p ∣ a.1 ∧
  b = (a.1 / p * ordCompl[2] (p+1), p, a.2.2 * (1 + 1 / (p : ℚ)))

theorem oc_lt (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    ordCompl[2] (p+1) < p ∧ 0 < ordCompl[2] (p+1) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hodd := hp.odd_of_ne_two hp2
  have h2 : 2 ∣ p + 1 := by rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  have hv : 1 ≤ (p+1).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2
  refine ⟨?_, Nat.ordCompl_pos 2 (by omega)⟩
  have hpow : 2 ≤ 2 ^ (p+1).factorization 2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p+1).factorization 2 := Nat.pow_le_pow_right (by norm_num) hv
  have := hp.two_le
  calc (p + 1) / 2 ^ (p+1).factorization 2 ≤ (p + 1) / 2 := Nat.div_le_div_left hpow (by norm_num)
    _ < p := by omega

theorem not_dvd_small (p x : ℕ) (hx : 0 < x) (hxp : x < p) : ¬ p ∣ x := by
  intro h; have := Nat.le_of_dvd hx h; omega

theorem strip (d : ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181) →
    ∀ (n last0 : ℕ) (w : ℚ), (last0 = 0 ∨ ∀ p ∈ T, p < last0) →
    n * (∏ p ∈ T, ordCompl[2] (p+1)) = d * ∏ p ∈ T, p →
    ∃ last, ReflTransGen R (n, last0, w) (d, last, w * ∏ p ∈ T, (1 + 1 / (p : ℚ))) := by
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ n last0 w _ heq
    simp only [Finset.prod_empty, mul_one] at heq
    refine ⟨last0, ?_⟩
    simp only [Finset.prod_empty, mul_one]
    rw [heq]
  | insert a s hmax ih =>
    intro hT n last0 w hlast heq
    have has : a ∉ s := fun h => lt_irrefl a (hmax a h)
    obtain ⟨ha, ha3, ha19, ha181⟩ := hT a (Finset.mem_insert_self a s)
    have hTs : ∀ p ∈ s, p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 :=
      fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert has, Finset.prod_insert has] at heq
    obtain ⟨hca, hca0⟩ := oc_lt a ha ha3
    have hnc : ¬ a ∣ ∏ p ∈ s, ordCompl[2] (p+1) := by
      intro h
      obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finset_prod_iff ha.prime _).mp h
      obtain ⟨hcq, hcq0⟩ := oc_lt q (hTs q hq).1 (hTs q hq).2.1
      exact not_dvd_small a _ hcq0 (lt_trans hcq (hmax q hq)) hqd
    have han : a ∣ n := by
      have : a ∣ n * (ordCompl[2] (a+1) * ∏ p ∈ s, ordCompl[2] (p+1)) := by
        rw [heq]; exact ⟨d * ∏ p ∈ s, p, by ring⟩
      rcases (Nat.Prime.dvd_mul ha).mp this with h | h
      · exact h
      · rcases (Nat.Prime.dvd_mul ha).mp h with h' | h'
        · exact absurd h' (not_dvd_small a _ hca0 hca)
        · exact absurd h' hnc
    obtain ⟨m, rfl⟩ := han
    have hm : a * m / a = m := Nat.mul_div_cancel_left m ha.pos
    have heq' : (m * ordCompl[2] (a+1)) * (∏ p ∈ s, ordCompl[2] (p+1)) = d * ∏ p ∈ s, p := by
      apply Nat.eq_of_mul_eq_mul_left ha.pos
      calc a * ((m * ordCompl[2] (a+1)) * ∏ p ∈ s, ordCompl[2] (p+1))
          = a * m * (ordCompl[2] (a+1) * ∏ p ∈ s, ordCompl[2] (p+1)) := by ring
        _ = d * (a * ∏ p ∈ s, p) := heq
        _ = a * (d * ∏ p ∈ s, p) := by ring
    obtain ⟨last, path⟩ := ih hTs (m * ordCompl[2] (a+1)) a (w * (1 + 1 / (a : ℚ)))
      (Or.inr hmax) heq'
    refine ⟨last, ReflTransGen.head (b := (m * ordCompl[2] (a+1), a, w * (1 + 1 / (a : ℚ)))) ?_ ?_⟩
    · refine ⟨a, ha, ha3, ha19, ha181, ?_, Dvd.intro m rfl, ?_⟩
      · rcases hlast with h | h
        · exact Or.inl h
        · exact Or.inr (h a (Finset.mem_insert_self a s))
      · simp only [hm]
    · have e : w * ∏ p ∈ insert a s, (1 + 1 / (p : ℚ)) =
          w * (1 + 1 / (a : ℚ)) * ∏ p ∈ s, (1 + 1 / (p : ℚ)) := by
        rw [Finset.prod_insert has]; ring
      rw [e]; exact path

end E1052R7H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1.H1 := by
  intro n d T hT heq
  obtain ⟨last, h⟩ := E1052R7H2R1H1.strip d T hT n 0 1 (Or.inl rfl) heq
  rw [one_mul] at h
  exact ⟨last, h⟩
