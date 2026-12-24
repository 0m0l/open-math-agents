import OMAStatements.S_mo_164682
import Mathlib
/-- `t = 5` iff `4 ∤ 2^(α+1) b^(p+1)` iff `α = 0` and `b` odd, and then parity of the equation forces
`a, c` odd; the genus of `X_0(2^u)` is `0` for `u ≤ 4` and `1` for `u = 5`, checked by evaluation. -/
theorem OMA.solution : type_of% @OMA.S_mo_164682.main := by
  intro p α t a b c hac heq ht hdiv
  have key : t = 5 ↔ α = 0 ∧ ¬ 2 ∣ a * b * c := by
    constructor
    · intro h5
      have hn : ¬ (4 : Int) ∣ 2 ^ (α + 1) * b ^ (p + 1) := by
        intro h4; have := hdiv.mpr h4; omega
      have hα : α = 0 := by
        by_contra hα
        apply hn
        obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
        exact Dvd.dvd.mul_right ⟨2 ^ k, by ring⟩ _
      subst hα
      have hb : ¬ Even b := by
        intro hb
        apply hn
        obtain ⟨m, hm⟩ := (Int.even_pow.mpr ⟨hb, by omega⟩ : Even (b ^ (p + 1)))
        rw [hm]; omega
      have hsum : Even (a ^ (p + 1) + c ^ (p + 1)) := by
        have : a ^ (p + 1) + c ^ (p + 1) = 2 * (-(b ^ (p + 1))) := by linear_combination heq
        rw [this]; exact even_two_mul _
      rw [Int.even_add, Int.even_pow, Int.even_pow] at hsum
      have ha : ¬ Even a := by
        intro ha
        exact hac ⟨even_iff_two_dvd.mp ha, even_iff_two_dvd.mp (hsum.mp ⟨ha, by omega⟩).1⟩
      have hc : ¬ Even c := by
        intro hc
        exact hac ⟨even_iff_two_dvd.mp (hsum.mpr ⟨hc, by omega⟩).1, even_iff_two_dvd.mp hc⟩
      refine ⟨rfl, ?_⟩
      rw [← even_iff_two_dvd, Int.even_mul, Int.even_mul]
      tauto
    · rintro ⟨rfl, hodd⟩
      have hb : ¬ Even b := by
        intro hb; apply hodd
        rw [← even_iff_two_dvd, Int.even_mul, Int.even_mul]; exact Or.inl (Or.inr hb)
      have hbp : ¬ Even (b ^ (p + 1)) := by
        rw [Int.even_pow]; tauto
      rw [Int.not_even_iff_odd] at hbp
      obtain ⟨m, hm⟩ := hbp
      have h4 : ¬ (4 : Int) ∣ 2 ^ (0 + 1) * b ^ (p + 1) := by
        rw [hm]; omega
      have : ¬ t ≤ 3 := fun h => h4 (hdiv.mp h)
      omega
  refine ⟨key, ?_⟩
  rw [← key]
  have hg : ∀ u, u ≤ 4 → ¬ 0 < OMA.S_mo_164682.genusX0Pow2 u := by
    intro u hu
    interval_cases u <;> decide
  have hg5 : 0 < OMA.S_mo_164682.genusX0Pow2 5 := by decide
  constructor
  · rintro ⟨u, hu, hpos⟩
    by_contra h5
    exact hg u (by omega) hpos
  · intro h5
    exact ⟨5, by omega, hg5⟩
