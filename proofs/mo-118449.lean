import OMAStatements.S_mo_118449
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

open OMA.S_mo_118449

namespace OMA.P_mo_118449

theorem npowG_eq_pow {G : Type} [Group G] (g : G) (n : ℕ) :
    npowG g n = g ^ n := by
  induction n with
  | zero => simp [npowG]
  | succ n ih => simp [npowG, ih, pow_succ]

theorem zpowG_eq_zpow {G : Type} [Group G] (g : G) (n : ℤ) :
    zpowG g n = g ^ n := by
  cases n with
  | ofNat n => simpa [zpowG, zpow_natCast] using npowG_eq_pow g n
  | negSucc n => simp [zpowG, npowG_eq_pow, zpow_negSucc]

theorem left_mul {U K : Type} [CommGroup U] [CommGroup K]
    (ρ : U → K) (eps : K) (hρ : ∀ u v, ρ (u * v) = ρ u * ρ v)
    (a c b : U × ℤ) :
    tameSymbol ρ eps (a.1 * c.1, a.2 + c.2) b =
      tameSymbol ρ eps a b * tameSymbol ρ eps c b := by
  simp only [tameSymbol, zpowG_eq_zpow, add_mul, neg_add, hρ, mul_zpow, zpow_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem split_iff (K : Type) [Field K] (h₂ : (2 : K) ≠ 0)
    (α : K) (hα : α ≠ 0) :
    isSplitSingularConic α ↔ ∃ r : K, r * r = α := by
  constructor
  · rintro ⟨a, b, c, d, _, h⟩
    have hac : a * c = 1 := by simpa using h 1 0
    have ha : a ≠ 0 := by
      intro ha
      simp [ha] at hac
    have hz : a * (-b / a) + b = 0 := by
      field_simp [ha]
      <;> ring
    have he := h (-b / a) 1
    simp only [mul_one, hz, zero_mul, one_mul] at he
    exact ⟨-b / a, sub_eq_zero.mp he.symm⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun he => hα (by simp [he])
    refine ⟨1, -r, 1, r, ?_, fun x y => by ring⟩
    convert mul_ne_zero h₂ hr using 1 <;> ring

theorem two_not_square_ratio (p q : ℤ) (hq : q ≠ 0) :
    2 * (q * q) ≠ p * p := by
  intro h
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have h' : (2 : ℚ) * ((q : ℚ) * q) = (p : ℚ) * p := by exact_mod_cast h
  have hs : IsSquare (2 : ℚ) := by
    refine ⟨(p : ℚ) / q, ?_⟩
    field_simp [hq']
    nlinarith only [h']
  have hi : Irrational (Real.sqrt ((2 : ℚ) : ℝ)) := by
    simpa using irrational_sqrt_two
  exact (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)).mp hi hs

end OMA.P_mo_118449

open OMA.P_mo_118449

theorem OMA.solution : type_of% @OMA.S_mo_118449.main := by
  refine ⟨?_, split_iff, two_not_square_ratio, ?_, ?_⟩
  · intro U K _ _ ρ eps hρ _
    refine ⟨left_mul ρ eps hρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      simp only [tameSymbol, zpowG_eq_zpow, mul_add, hρ, mul_zpow, zpow_add]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · intro a b
      refine ⟨ρ a.1 ^ b.2 * (ρ b.1 ^ a.2)⁻¹, ?_⟩
      simp only [tameSymbol, zpowG_eq_zpow, zpow_neg]
      rw [mul_comm b.2 a.2]
      group
    · intro u w
      simp [tameSymbol, zpowG_eq_zpow]
    · intro a
      simp only [tameSymbol, zpowG_eq_zpow, zpow_neg]
      group
    · intro a b c
      refine ⟨tameSymbol ρ eps c b, ?_⟩
      rw [two_mul, left_mul ρ eps hρ a (c.1 * c.1, c.2 + c.2) b]
      rw [left_mul ρ eps hρ c c b]
    · intro u
      have h : tameSymbol ρ eps (u, 0) (1, 1) = ρ u := by
        simp [tameSymbol, zpowG_eq_zpow]
      refine ⟨h, ?_⟩
      rw [h]
      simp only [sameModSq, one_mul, eq_comm]
    · intro u m
      refine ⟨ρ u ^ m, ?_⟩
      simp [tameSymbol, zpowG_eq_zpow, two_mul, zpow_add]
  · intro R _ π r
    have h (u y z : R) :
        (π * u + r * y) * (π * u + r * y) - r * r * (y * y) - π * (z * z) =
          π * (u * (π * u + 2 * r * y) - z * z) := by ring
    refine ⟨h, ?_, ?_, ?_⟩
    · intro hπ u y z
      rw [← sub_eq_zero, h, ← sub_eq_zero (a := u * (π * u + 2 * r * y))]
      exact ⟨hπ _, fun hz => by rw [hz, mul_zero]⟩
    · unfold mat3Det
      ring
    · intro α m x y z
      dsimp only
      constructor
      · congr 1
        ring
      · unfold mat3Det
        ring
  · refine ⟨?_, ?_, ?_⟩
    · rintro E τ γ _ _ ⟨e, k, hk⟩ ⟨S, hτ, hγ⟩
      have hi (n : ℕ) : S (iter γ n e) ↔ S e := by
        induction n with
        | zero => rfl
        | succ n ih => exact (hγ (iter γ n e)).trans ih
      have he := hi k
      rw [hk] at he
      have hn := hτ e
      tauto
    · rintro ⟨S, hτ, hγ⟩
      have h₁ := hτ false
      have h₂ := hγ false
      tauto
    · exact ⟨fun b => b = true, fun b => by cases b <;> decide, fun _ => Iff.rfl⟩
