import OMAStatements.S_mo_199911
import Mathlib

open OMA.S_mo_199911 in
lemma OMA.e10 (U : Submodule ℂ (ℂ × ℂ)) (h0 : U ≠ ⊥) (hU : stableUnderShear U) : ((1:ℂ), (0:ℂ)) ∈ U := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hd : shear x - x ∈ U := U.sub_mem (hU x hx) hx
  have hd' : shear x - x = (x.2, 0) := by ext <;> simp [shear]
  rw [hd'] at hd
  by_cases h2 : x.2 = 0
  · have h1 : x.1 ≠ 0 := by
      intro h1; exact hx0 (Prod.ext h1 h2)
    have := U.smul_mem (x.1)⁻¹ hx
    have e : (x.1)⁻¹ • x = ((1:ℂ), (0:ℂ)) := by ext <;> simp [h1, h2]
    rwa [e] at this
  · have := U.smul_mem (x.2)⁻¹ hd
    have e : (x.2)⁻¹ • ((x.2, 0) : ℂ × ℂ) = ((1:ℂ), (0:ℂ)) := by ext <;> simp [h2]
    rwa [e] at this

open OMA.S_mo_199911 in
theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  refine ⟨⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have : ((1:ℂ), (0:ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h] at this; simp at this
  · intro h
    have : ((0:ℂ), (1:ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by rw [h]; trivial
    simp at this
  · rintro ⟨g, hg⟩ x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢
    have hs : ∀ y : ℂ × ℂ, (shear y).2 = y.2 := fun y => rfl
    have hsi : ∀ y : ℂ × ℂ, (shear⁻¹ y).2 = y.2 := by
      intro y
      have h := congrArg Prod.snd (shear.apply_symm_apply y)
      exact h.symm.trans (hs _) |>.symm ▸ rfl
    have key : ∀ n : ℤ, ∀ y : ℂ × ℂ, ((shear ^ n) y).2 = y.2 := by
      intro n
      induction n using Int.induction_on with
      | zero => intro y; simp
      | succ k ih => intro y; rw [zpow_add_one, LinearEquiv.mul_apply, ih, hs]
      | pred k ih => intro y; rw [zpow_sub_one, LinearEquiv.mul_apply, ih, hsi]
    have key := fun n => key n x
    rw [key, hx]
  · intro U V hU hV sU sV hd
    have h1 := OMA.e10 U hU sU
    have h2 := OMA.e10 V hV sV
    have := Submodule.disjoint_def.1 hd _ h1 h2
    simp at this
