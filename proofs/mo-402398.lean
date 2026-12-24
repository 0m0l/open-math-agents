import OMAStatements.S_mo_402398
import Mathlib

namespace OMA_Helpers

lemma mono_sub {x y t : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (ht0 : 0 ≤ t) (ht : t < 1) :
    x - x ^ t ≤ y - y ^ t := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ y / x := by rwa [le_div_iff₀ hx0, one_mul]
  have h2 : (y / x) ^ t ≤ y / x := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 ht.le
  have h3 : x ^ t ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx ht.le
  have h4 : y ^ t = x ^ t * (y / x) ^ t := by
    rw [← Real.mul_rpow hx0.le (by linarith)]
    congr 1
    field_simp
  have h5 : 0 < x ^ t := Real.rpow_pos_of_pos hx0 t
  have h6 : x * (y / x) = y := by field_simp
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h2 h5.le,
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1)]

lemma no_prime (p : ℕ) (hp : Nat.Prime p) :
    ¬ ((126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 126) := by
  rintro ⟨h1, h2⟩
  have h3 : (126 : ℝ) ^ ((21 : ℝ) / 40) < 13 := by
    apply lt_of_pow_lt_pow_left₀ 40 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (21 : ℝ) / 40 * ((40 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    norm_num
  have h4 : 113 < p := by
    have : (113 : ℝ) < p := by linarith
    exact_mod_cast this
  have h5 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> revert hp <;> norm_num

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_402398.main := by
  refine ⟨?_, ?_, ?_, OMA_Helpers.no_prime, ?_⟩
  · intro x hx
    have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
    refine ⟨p, hp, (Nat.lt_of_floor_lt h1).le, ?_⟩
    have h3 : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith
  · rintro x a b hx hab ⟨p, hp, h1, h2⟩
    have := Real.rpow_le_rpow_of_exponent_le hx hab
    exact ⟨p, hp, by linarith, h2⟩
  · intro t x₀ ps k ht0 ht hlarge hps _ hgap hk x hx
    have hx1 : 1 ≤ x := by
      have : (1 : ℝ) ≤ ps 0 := by exact_mod_cast (hps 0 (Nat.zero_le k)).one_lt.le
      linarith
    have hpos : 0 < x ^ t := Real.rpow_pos_of_pos (by linarith) t
    have key : ∀ j ≤ k, x ≤ (ps j : ℝ) →
        ∃ p : ℕ, Nat.Prime p ∧ x - x ^ t ≤ (p : ℝ) ∧ (p : ℝ) ≤ x := by
      intro j
      induction j with
      | zero => exact fun h0 h => ⟨ps 0, hps 0 h0, by linarith, hx⟩
      | succ j ih =>
        intro hj h
        rcases le_total x (ps j : ℝ) with h' | h'
        · exact ih (by omega) h'
        · exact ⟨ps j, hps j (by omega),
            (OMA_Helpers.mono_sub hx1 h ht0 ht).trans (hgap j (by omega)), h'⟩
    rcases lt_or_ge x₀ x with h | h
    · exact hlarge x h
    · exact key k le_rfl (h.trans hk)
  · intro x₀ h
    by_contra hc
    obtain ⟨p, hp, h12⟩ := h 126 (not_le.1 hc)
    exact OMA_Helpers.no_prime p hp h12
