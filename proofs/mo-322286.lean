import OMAStatements.S_mo_322286
import Mathlib

-- Problem: mo-322286
-- Upstream: https://mathoverflow.net/questions/322286
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux322286
open Finset

theorem sumpow (p : ℕ) [Fact p.Prime] (i : ℕ) :
    ∑ x : ZMod p, x ^ i = if i ≠ 0 ∧ (p - 1) ∣ i then -1 else 0 := by
  classical
  by_cases hi : i = 0
  · simp [hi]
  have h1 : ∑ x : ZMod p, x ^ i = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ i) := by
    let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
    have : univ.map φ = univ \ {0} := by
      ext x
      simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
        mem_singleton, φ]
      exact isUnit_iff_ne_zero (a := x)
    calc
      ∑ x : ZMod p, x ^ i = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ i := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hi, add_zero]
      _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ i) := by simp [φ, ← this, univ.sum_map φ]
  rw [h1, FiniteField.sum_pow_units (ZMod p) i, ZMod.card]
  simp [hi]

theorem count (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((OMA.S_mo_322286.N p : ℕ) : ZMod p) = ∑ x : ZMod p, (x ^ 3 + 1) ^ (p / 2) := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h1 : OMA.S_mo_322286.N p
      = ∑ x : ZMod p, (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card := by
    unfold OMA.S_mo_322286.N
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have h2 : ∀ x : ZMod p,
      (((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 1)).card : ℕ) : ZMod p)
        = (x ^ 3 + 1) ^ (p / 2) + 1 := by
    intro x
    have := quadraticChar_card_sqrts hF (x ^ 3 + 1)
    have h3 := quadraticChar_eq_pow_of_char_ne_two' hF (x ^ 3 + 1)
    rw [ZMod.card] at h3
    rw [← h3]
    have h4 : (({y : ZMod p | y ^ 2 = x ^ 3 + 1}.toFinset.card : ℤ) : ZMod p)
        = ((quadraticChar (ZMod p) (x ^ 3 + 1) + 1 : ℤ) : ZMod p) := by rw [this]
    push_cast at h4
    rw [← h4]
    congr 2
    ext y
    simp
  rw [h1]
  push_cast
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_add_distrib]
  simp

theorem expand (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, (x ^ 3 + 1) ^ (p / 2)
      = ∑ k ∈ range (p / 2 + 1), ((p / 2).choose k : ZMod p) *
          (if 3 * k ≠ 0 ∧ (p - 1) ∣ 3 * k then -1 else 0) := by
  simp_rw [add_pow, one_pow, mul_one, ← pow_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, sumpow, mul_comm]

theorem choose_ne (p : ℕ) [Fact p.Prime] (m k : ℕ) (hm : m < p) (hk : k ≤ m) :
    ((m.choose k : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h2 : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc]
    exact Dvd.dvd.mul_right h _
  exact absurd ((Nat.Prime.dvd_factorial hp).1 h2) (by omega)

end OMA.Aux322286

theorem OMA.solution : type_of% @OMA.S_mo_322286.main := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [← ZMod.natCast_eq_zero_iff, OMA.Aux322286.count p (by omega), OMA.Aux322286.expand]
  constructor
  · intro hne
    by_contra hc
    apply hne
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg, mul_zero]
    rintro ⟨h0, d, hd⟩
    have : d = 1 := by
      have : d < 2 := by
        by_contra hd2
        have : (p - 1) * 2 ≤ (p - 1) * d := Nat.mul_le_mul_left _ (by omega)
        omega
      have : d ≠ 0 := by rintro rfl; omega
      omega
    subst this
    omega
  · intro h1
    rw [Finset.sum_eq_single ((p - 1) / 3)]
    · rw [if_pos ⟨by omega, ⟨1, by omega⟩⟩]
      simpa using OMA.Aux322286.choose_ne p (p / 2) ((p - 1) / 3) (by omega) (by omega)
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      rw [if_neg, mul_zero]
      rintro ⟨h0, d, hd⟩
      have : d = 1 := by
        have : d < 2 := by
          by_contra hd2
          have : (p - 1) * 2 ≤ (p - 1) * d := Nat.mul_le_mul_left _ (by omega)
          omega
        have : d ≠ 0 := by rintro rfl; omega
        omega
      subst this
      omega
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
