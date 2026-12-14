import OMAStatements.S_mo_424839
import Mathlib
theorem OMA.zmod2_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  refine ⟨fun {K Γ} _ _ p _ _ _ v => ?_, ?_⟩
  · constructor
    · intro h x hx
      have h1 := h x
      rw [frobeniusEquiv_apply, frobenius_def, map_pow] at h1
      have hv : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hp : 1 < p := (Fact.out : p.Prime).one_lt
      have h2 : v x ^ (p - 1) = 1 := by
        have e : v x ^ p = v x ^ (p - 1) * v x := by
          rw [← pow_succ]; congr 1; omega
        rw [e] at h1
        exact (mul_eq_right₀ hv).mp h1
      set u : Γˣ := Units.mk0 (v x) hv with hu
      have h3 : u ^ (p - 1) = 1 ^ (p - 1) := by
        rw [one_pow]; ext; simp [hu, h2]
      have h4 : u = 1 := (pow_left_strictMono (by omega : p - 1 ≠ 0)).injective h3
      have := congrArg Units.val h4
      simpa [hu] using this
    · intro h x
      by_cases hx : x = 0
      · simp [hx]
      · have hx' : frobeniusEquiv K p x ≠ 0 := by simpa using hx
        rw [h _ hx', h _ hx]
  · intro H
    obtain ⟨Γ, _, v, ⟨x, hx, hvx⟩, -⟩ := H (ZMod 2) (RingEquiv.refl _)
    apply hvx
    have : x = 1 := OMA.zmod2_eq_one x hx
    rw [this, map_one]
