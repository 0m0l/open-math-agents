import OMAStatements.S_mo_131920
import Mathlib

open OMA.S_mo_131920

private lemma not_sq_of_padicVal_one {m : ℤ} (h3 : 3 ∣ m) (h9 : ¬ (9 ∣ m)) :
    ¬ ∃ r : ℤ, r ^ 2 = m := by
  rintro ⟨r, hr⟩
  have h3r : 3 ∣ r := by
    have hp : Prime (3 : ℤ) := Int.prime_three
    have hdv : (3 : ℤ) ∣ r * r := by rw [← sq, hr]; exact h3
    exact (hp.dvd_or_dvd hdv).elim id id
  obtain ⟨s, rfl⟩ := h3r
  exact h9 ⟨s ^ 2, by rw [← hr]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_131920.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Weight-2 Hecke algebra basis and discriminant 9
    refine ⟨fun ⟨a, b⟩ ↦ ?_, by decide, ?_⟩
    · constructor
      · rintro ⟨c, hc⟩; exact ⟨a, c, Prod.ext rfl (by omega)⟩
      · rintro ⟨c₁, c₂, h⟩
        simp only [Prod.mk.injEq] at h
        exact ⟨c₂, by omega⟩
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have h : padicValNat 3 (3 ^ 2) = 2 := padicValNat.prime_pow 2
      simpa [padicValInt] using h
  · -- 2. Weight-4 Hecke algebra discriminant 4d for d = ±3
    intro d hd
    have hdisc : disc2 quadTrace (quadMul d) (1, 0) (0, 1) = 4 * d := by
      unfold disc2 quadTrace quadMul; ring
    have hval : padicValInt 3 (4 * d) = 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      rcases hd with rfl | rfl
      · change padicValNat 3 12 = 1
        rw [show (12 : ℕ) = 3 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num)]
        have h4 : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
        simp [h4]
      · change padicValNat 3 12 = 1
        rw [show (12 : ℕ) = 3 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num)]
        have h4 : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
        simp [h4]
    refine ⟨hdisc, hval, not_sq_of_padicVal_one ?_ ?_⟩
    · rcases hd with rfl | rfl <;> decide
    · rcases hd with rfl | rfl <;> decide
  · -- 3. Non-constancy and non-squareness from 9*u1 vs 3*u2
    intro u₁ u₂ hu₁ hu₂
    refine ⟨fun heq ↦ hu₂ ⟨3 * u₁, by omega⟩, not_sq_of_padicVal_one ⟨u₂, rfl⟩ ?_⟩
    rintro ⟨q, hq⟩
    exact hu₂ ⟨q, by omega⟩
  · -- 4. Emerton's smooth ramified model X^2 - (15 - 3k)
    refine ⟨fun X ↦ ⟨by ring, by norm_num⟩, fun k X hX ↦ ?_, fun K _ h3 k X h0 ↦ h3 (congrArg Prod.fst h0)⟩
    have h3X : (3 : ℤ) ∣ X := by
      have hp : Prime (3 : ℤ) := Int.prime_three
      have hd : (3 : ℤ) ∣ X * X := ⟨5 - k, by rw [← sq, hX]; ring⟩
      exact (hp.dvd_or_dvd hd).elim id id
    obtain ⟨s, rfl⟩ := h3X
    exact ⟨⟨s, rfl⟩, ⟨s ^ 2, by ring⟩⟩
  · -- 5. Simple-root smoothness criterion
    intro K _ Δ t₀ _ hderiv h0
    exact hderiv (neg_eq_zero.mp (congrArg Prod.fst h0))
