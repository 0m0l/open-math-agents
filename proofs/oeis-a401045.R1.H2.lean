import OMAReductions.R_oeis_a401045_R1
import Mathlib

/-!
# Proof of oeis-a401045.R1.H2

For every positive integer B, at most 24 * B ^ 2 integers u in [B, B ^ 3]
make either 50 * u ^ 2 - 3 or 50 * u ^ 2 + 3 a proper prime power p ^ e.
Since 50 * u ^ 2 ± 3 is odd and equals 2 or 3 mod 5 (neither a square mod 5),
we have p >= 3, p odd, and e >= 3. Writing e = 3 * j + 3 + r with 0 <= r < 3
and encoding u as (sign, 2 ^ j * p, r) embeds the exceptional set injectively
into Fin 2 x Fin (4 * B ^ 2) x Fin 3, which has cardinality 24 * B ^ 2.
-/
-- Credit: @longvvy

namespace OMA.R_oeis_a401045_R1

open Finset

private lemma sq_mod_five (x : ℕ) :
    x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have hx : x % 5 < 5 := Nat.mod_lt x (by decide)
  interval_cases x % 5 <;> decide

private lemma proper_prime_pow_exp_ge_three {u m : ℕ} (hu : 1 ≤ u)
    (hm : m = 50 * u ^ 2 - 3 ∨ m = 50 * u ^ 2 + 3)
    (hpp : IsPrimePow m) (hnp : ¬ m.Prime) :
    ∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ p % 2 = 1 ∧ p ^ e = m := by
  rw [isPrimePow_nat_iff] at hpp
  rcases hpp with ⟨p, e, hp, he_pos, hpe⟩
  have hu2 : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u (by omega)
  have h50_2 : 50 * u ^ 2 = 2 * (25 * u ^ 2) := by ring
  have h50_5 : 50 * u ^ 2 = 5 * (10 * u ^ 2) := by ring
  have hm_odd : m % 2 = 1 := by
    rcases hm with rfl | rfl <;> omega
  have hm_mod5 : m % 5 = 2 ∨ m % 5 = 3 := by
    rcases hm with rfl | rfl
    · left; omega
    · right; omega
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have hp2 : p % 2 = 0 := by omega
    have hpe2 : p ^ e % 2 = 0 := by
      rw [Nat.pow_mod, hp2]
      have : 0 ^ e = 0 := Nat.zero_pow he_pos
      simp [this]
    rw [hpe] at hpe2
    omega
  have he_ne_1 : e ≠ 1 := by
    intro h1
    subst h1
    simp at hpe
    rw [← hpe] at hnp
    exact hnp hp
  have he_ne_2 : e ≠ 2 := by
    intro h2
    subst h2
    rw [← hpe] at hm_mod5
    have hsq := sq_mod_five p
    omega
  have he3 : 3 ≤ e := by omega
  exact ⟨p, e, hp, he3, hp_odd, hpe⟩

private lemma encode_exists {B u : ℕ} (hB : 0 < B) (huB : B ≤ u) (huB3 : u ≤ B ^ 3)
    (hbad : (IsPrimePow (50 * u ^ 2 - 3) ∧ ¬ (50 * u ^ 2 - 3).Prime) ∨
            (IsPrimePow (50 * u ^ 2 + 3) ∧ ¬ (50 * u ^ 2 + 3).Prime)) :
    ∃ v : Fin 2 × Fin (4 * B ^ 2) × Fin 3, ∃ j p : ℕ,
      p.Prime ∧ p % 2 = 1 ∧ v.2.1.val = 2 ^ j * p ∧
      (if v.1 = 0 then 50 * u ^ 2 - 3 else 50 * u ^ 2 + 3) = p ^ (3 * j + 3 + v.2.2.val) := by
  have hu1 : 1 ≤ u := by omega
  have hex : ∃ s : Fin 2, ∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ p % 2 = 1 ∧
      p ^ e = (if s = 0 then 50 * u ^ 2 - 3 else 50 * u ^ 2 + 3) := by
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨p, e, hp, he, hpo, hpe⟩ :=
        proper_prime_pow_exp_ge_three hu1 (Or.inl rfl) h1 h2
      exact ⟨0, p, e, hp, he, hpo, by simpa using hpe⟩
    · obtain ⟨p, e, hp, he, hpo, hpe⟩ :=
        proper_prime_pow_exp_ge_three hu1 (Or.inr rfl) h1 h2
      exact ⟨1, p, e, hp, he, hpo, by simpa using hpe⟩
  rcases hex with ⟨s, p, e, hp, he3, hpo, hpe⟩
  let j := (e - 3) / 3
  let r_nat := (e - 3) % 3
  have hr_lt : r_nat < 3 := Nat.mod_lt (e - 3) (by decide)
  have he_eq : e = 3 * j + 3 + r_nat := by
    have := Nat.div_add_mod (e - 3) 3
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hk_pow_lt : (2 ^ j * p) ^ 3 < (4 * B ^ 2) ^ 3 := by
    have h1 : (2 ^ j * p) ^ 3 = 2 ^ (3 * j) * p ^ 3 := by ring
    have h2 : 2 ^ (3 * j) ≤ p ^ (3 * j) := Nat.pow_le_pow_left (by omega) (3 * j)
    have h3 : 2 ^ (3 * j) * p ^ 3 ≤ p ^ (3 * j) * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) h2
    have h4 : p ^ (3 * j) * p ^ 3 = p ^ (3 * j + 3) := by rw [← pow_add]
    have h5 : p ^ (3 * j + 3) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
    have hu_sq : u ^ 2 ≤ (B ^ 3) ^ 2 := Nat.pow_le_pow_left huB3 2
    have hB6 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B hB
    have hm_le : (if s = 0 then 50 * u ^ 2 - 3 else 50 * u ^ 2 + 3) ≤ 50 * u ^ 2 + 3 := by
      split_ifs <;> omega
    have hbound : 50 * u ^ 2 + 3 < (4 * B ^ 2) ^ 3 := by
      have hB6_eq : (B ^ 3) ^ 2 = B ^ 6 := by ring
      have h4B_eq : (4 * B ^ 2) ^ 3 = 64 * B ^ 6 := by ring
      omega
    omega
  have hk_lt : 2 ^ j * p < 4 * B ^ 2 := by
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 3
    omega
  exact ⟨(s, ⟨2 ^ j * p, hk_lt⟩, ⟨r_nat, hr_lt⟩), j, p, hp, hpo, rfl, by rw [← he_eq, hpe]⟩

end OMA.R_oeis_a401045_R1

theorem OMA.solution : OMA.R_oeis_a401045_R1.H2 := by
  classical
  intro B hB
  let bad := (Finset.Icc B (B ^ 3)).filter fun u ↦
    (IsPrimePow (50 * u ^ 2 - 3) ∧ ¬ (50 * u ^ 2 - 3).Prime) ∨
    (IsPrimePow (50 * u ^ 2 + 3) ∧ ¬ (50 * u ^ 2 + 3).Prime)
  change bad.card ≤ 24 * B ^ 2
  let enc (u : ℕ) (hu : u ∈ bad) :=
    OMA.R_oeis_a401045_R1.encode_exists hB
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
      (Finset.mem_filter.mp hu).2
  let f : ℕ → Fin 2 × Fin (4 * B ^ 2) × Fin 3 := fun u ↦
    if hu : u ∈ bad then Classical.choose (enc u hu) else (0, ⟨0, by positivity⟩, 0)
  have hcard_univ : (Finset.univ : Finset (Fin 2 × Fin (4 * B ^ 2) × Fin 3)).card = 24 * B ^ 2 := by
    simp
    ring
  rw [← hcard_univ]
  apply Finset.card_le_card_of_injOn f
  · intro u _
    exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ hfeq
    have h₁ : f u₁ = Classical.choose (enc u₁ hu₁) := dif_pos hu₁
    have h₂ : f u₂ = Classical.choose (enc u₂ hu₂) := dif_pos hu₂
    have hv_eq : Classical.choose (enc u₁ hu₁) = Classical.choose (enc u₂ hu₂) := by
      rw [← h₁, ← h₂, hfeq]
    obtain ⟨j₁, p₁, hp₁, hpo₁, hk₁, heqn₁⟩ := Classical.choose_spec (enc u₁ hu₁)
    obtain ⟨j₂, p₂, hp₂, hpo₂, hk₂, heqn₂⟩ := Classical.choose_spec (enc u₂ hu₂)
    have h2jp : 2 ^ j₁ * p₁ = 2 ^ j₂ * p₂ := by
      rw [← hk₁, ← hk₂, hv_eq]
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : 2 ^ j₁ * p₁ = 2 ^ j₁ * (2 ^ (j₂ - j₁) * p₂) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, h2jp]
        have hp1_eq := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
        have hpos : 0 < j₂ - j₁ := by omega
        have heven : (2 ^ (j₂ - j₁) * p₂) % 2 = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hd, pow_succ', mul_assoc]
          omega
        omega
      · have hmul : 2 ^ j₂ * p₂ = 2 ^ j₂ * (2 ^ (j₁ - j₂) * p₁) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← h2jp]
        have hp2_eq := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
        have hpos : 0 < j₁ - j₂ := by omega
        have heven : (2 ^ (j₁ - j₂) * p₁) % 2 = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hd, pow_succ', mul_assoc]
          omega
        omega
    have hp_eq : p₁ = p₂ := by
      rw [hj_eq] at h2jp
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2jp
    have hr_eq : (Classical.choose (enc u₁ hu₁)).2.2.val =
        (Classical.choose (enc u₂ hu₂)).2.2.val := by
      rw [hv_eq]
    have hs_eq : (Classical.choose (enc u₁ hu₁)).1 =
        (Classical.choose (enc u₂ hu₂)).1 := by
      rw [hv_eq]
    have hval_eq : (if (Classical.choose (enc u₁ hu₁)).1 = 0 then 50 * u₁ ^ 2 - 3 else 50 * u₁ ^ 2 + 3) =
        (if (Classical.choose (enc u₁ hu₁)).1 = 0 then 50 * u₂ ^ 2 - 3 else 50 * u₂ ^ 2 + 3) := by
      rw [heqn₁, hs_eq, heqn₂, hp_eq, hj_eq, hr_eq]
    have hIcc₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
    have hIcc₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1
    have hu1_ge : 1 ≤ u₁ := by omega
    have hu2_ge : 1 ≤ u₂ := by omega
    have hu1_sq : 1 ≤ u₁ ^ 2 := Nat.one_le_pow 2 u₁ hu1_ge
    have hu2_sq : 1 ≤ u₂ ^ 2 := Nat.one_le_pow 2 u₂ hu2_ge
    have hsq_eq : u₁ ^ 2 = u₂ ^ 2 := by
      split_ifs at hval_eq <;> omega
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq
