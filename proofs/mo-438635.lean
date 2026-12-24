import OMAStatements.S_mo_438635
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_438635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz⟩
  · intro K _ i x y z hi h hne
    constructor
    · rcases hne with hx | hy | hz
      · exact Or.inl hx
      · exact Or.inr hy
      · by_contra hc
        grind
    · grind
  · intro K _ u v w h hne
    by_cases hu : u = 0
    · right
      have hw : w = 0 := by grind
      constructor
      · grind
      · grind
    · left
      exact ⟨hu, by grind⟩
  · intro G Bk BX BY mul d cx cy pull hadd hbd hex hpull b
    have hz : ∀ g, d b g = 0 := by
      intro g
      obtain ⟨hi, lo, hb⟩ := hbd b
      let gs : ℕ → G := fun k => Nat.rec g (fun _ x => mul x x) k
      have hgs : ∀ k : ℕ, d b (gs k) = 2 ^ k * d b g := by
        intro k
        induction k with
        | zero => simp [gs]
        | succ k ih =>
          show d b (mul (gs k) (gs k)) = _
          rw [hadd, ih]
          ring
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h1 := (hb (gs lo.natAbs)).1
        rw [hgs] at h1
        have hp : (0:ℤ) < 2 ^ lo.natAbs := by positivity
        have h2 := mul_le_mul_of_nonneg_left (show d b g ≤ -1 by omega) hp.le
        have h3 : ((lo.natAbs : ℕ) : ℤ) < 2 ^ lo.natAbs := by exact_mod_cast Nat.lt_two_pow_self
        have h4 : -((lo.natAbs : ℕ) : ℤ) ≤ lo := by omega
        linarith
      · have h1 := (hb (gs hi.natAbs)).2
        rw [hgs] at h1
        have hp : (0:ℤ) < 2 ^ hi.natAbs := by positivity
        have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ d b g by omega) hp.le
        have h3 : ((hi.natAbs : ℕ) : ℤ) < 2 ^ hi.natAbs := by exact_mod_cast Nat.lt_two_pow_self
        have h4 : hi ≤ ((hi.natAbs : ℕ) : ℤ) := by omega
        linarith
    obtain ⟨a, ha⟩ := hex b hz
    exact ⟨cy a, by rw [hpull, ha]⟩
