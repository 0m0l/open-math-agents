import OMAStatements.S_mo_199911
import Mathlib

open OMA.S_mo_199911 in
theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  constructor
  · refine ⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩
    · intro h
      have : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
      rw [h] at this
      simp at this
    · intro h
      have : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by rw [h]; trivial
      simp at this
    · have hnat : ∀ n : ℕ, ∀ x : ℂ × ℂ, ((shear ^ n) x).2 = x.2 := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [pow_succ]
          show ((shear ^ k) (shear x)).2 = x.2
          rw [ih]
          rfl
      have hinv : ∀ g : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ), (∀ x : ℂ × ℂ, (g x).2 = x.2) →
          ∀ x : ℂ × ℂ, (g⁻¹ x).2 = x.2 := by
        intro g hg x
        have e : g (g⁻¹ x) = x := by
          show (g * g⁻¹) x = x
          rw [mul_inv_cancel]
          rfl
        rw [← hg (g⁻¹ x), e]
      rintro ⟨g, n, rfl⟩ x hx
      have hx2 : x.2 = 0 := by simpa using hx
      have key : ((shear ^ n) x).2 = x.2 := by
        cases n with
        | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat k x
        | negSucc k => rw [zpow_negSucc]; exact hinv _ (hnat (k + 1)) x
      show (shear ^ n) x ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
      simp only [LinearMap.mem_ker, LinearMap.snd_apply]
      rw [key, hx2]
  · intro U V hU hV sU sV hd
    have key : ∀ W : Submodule ℂ (ℂ × ℂ), W ≠ ⊥ → stableUnderShear W →
        ((1 : ℂ), (0 : ℂ)) ∈ W := by
      intro W hW sW
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 hW
      by_cases h2 : x.2 = 0
      · have h1 : x.1 ≠ 0 := by
          intro h1
          exact hx0 (Prod.ext h1 h2)
        have := W.smul_mem (x.1)⁻¹ hx
        convert this using 1
        ext
        · simp [h1]
        · simp [h2]
      · have h3 := W.sub_mem (sW x hx) hx
        have := W.smul_mem (x.2)⁻¹ h3
        convert this using 1
        ext
        · simp [shear, h2]
        · simp [shear]
    have := (Submodule.disjoint_def.1 hd) _ (key U hU sU) (key V hV sV)
    simp at this
