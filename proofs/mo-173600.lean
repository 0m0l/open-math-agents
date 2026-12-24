import OMAStatements.S_mo_173600
import Mathlib

open OMA.S_mo_173600 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ a b
    apply Prod.ext
    · simp only [qf1Diff, qf1Mul]
      ring
    · rfl
  · intro k _ q h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 X_ne_zero)
  · intro k _ p
    change (∃ q, X ^ 2 * q = p) ↔ _
    conv_lhs =>
      arg 1
      ext q
      rw [eq_comm]
    change X ^ 2 ∣ p ↔ _
    rw [X_pow_dvd_iff, ← coeff_zero_eq_eval_zero]
    constructor
    · exact fun h => ⟨h 0 (by decide), h 1 (by decide)⟩
    · rintro ⟨h₀, h₁⟩ i hi
      interval_cases i <;> assumption
  · intro k _ s hs a b c
    let L : (Fin s → k) →ₗ[k] k × k × k :=
      { toFun := fun x => (∑ i, x i * a i, ∑ i, x i * b i, ∑ i, x i * c i)
        map_add' := by
          intro x y
          simp [add_mul, sum_add_distrib]
        map_smul' := by
          intro r x
          simp [mul_assoc, mul_sum] }
    by_contra! h
    have surj : Function.Surjective L := by
      rintro ⟨u, v, w⟩
      obtain ⟨x, hx, hy, hz⟩ := h u v w
      exact ⟨x, Prod.ext hx (Prod.ext hy hz)⟩
    have dim := LinearMap.finrank_le_finrank_of_surjective surj
    simp [Module.finrank_prod, Module.finrank_pi] at dim
    omega
  · intro k _ s hs a b c
    let L : (Fin s → k × k) →ₗ[k] (Fin 4 → k) :=
      { toFun := syzygyMap a b c
        map_add' := by
          intro x y
          funext i
          fin_cases i <;> simp [syzygyMap, add_mul, sum_add_distrib] <;> ring
        map_smul' := by
          intro r x
          funext i
          fin_cases i <;> simp [syzygyMap, mul_assoc, mul_sum, mul_add] }
    change ∃ x, x ≠ 0 ∧ L x = 0
    by_contra! h
    have inj : Function.Injective L := by
      intro x y e
      by_contra ne
      exact h (x - y) (sub_ne_zero.mpr ne) (by rw [map_sub, e, sub_self])
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi, Module.finrank_pi_fintype] at dim
    simp [Module.finrank_prod] at dim
    omega
  · intro C d
    let m := C + d + 1
    let n := 2 ^ (m * 3)
    have hm : (m + 1) ^ 3 ≤ n := by
      unfold n
      rw [pow_mul]
      exact Nat.pow_le_pow_left m.lt_two_pow_self 3
    have he : C + (m * 3 + 1) * d ≤ n := by
      apply le_trans _ hm
      have hd : d ≤ m := by unfold m; omega
      have hc : C ≤ m := by unfold m; omega
      nlinarith [Nat.mul_le_mul_left (m * 3 + 1) hd, Nat.zero_le (m ^ 3)]
    have hn : n + 1 ≤ 2 ^ (m * 3 + 1) := by
      rw [pow_succ]
      change n + 1 ≤ n * 2
      have : 0 < n := by unfold n; positivity
      omega
    refine ⟨n, ?_⟩
    calc
      C * (n + 1) ^ d < 2 ^ C * (2 ^ (m * 3 + 1)) ^ d :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right C.lt_two_pow_self (by positivity))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d))
      _ ≤ 2 ^ n := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) he
  · intro R _ f g h
    constructor
    · intro z hz
      exact h.1 z (congrArg Prod.snd hz)
    · rintro ⟨x, y⟩
      constructor
      · intro e
        change f * x + g * y = 0 at e
        obtain ⟨z, hx, hy⟩ := h.2 (-x) y (by rw [mul_neg]; exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans e))
        exact ⟨z, Prod.ext (by simp [koszulD2, ← hx]) hy.symm⟩
      · rintro ⟨z, hz⟩
        rw [← hz]
        simp only [koszulD1, koszulD2]
        ring
