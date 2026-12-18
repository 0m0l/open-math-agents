import OMAStatements.S_mo_182053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  let p : OMA.S_mo_182053.Event := ![0, 0, 0, 0]
  let r : OMA.S_mo_182053.Event := ![1, 3/5, 0, 0]
  let q : OMA.S_mo_182053.Event := ![2, 0, 0, 0]
  have i1 : OMA.S_mo_182053.interval p r = (4/5)^2 := by simp [OMA.S_mo_182053.interval, p, r] <;> norm_num
  have i2 : OMA.S_mo_182053.interval r q = (4/5)^2 := by simp [OMA.S_mo_182053.interval, q, r] <;> norm_num
  have i3 : OMA.S_mo_182053.interval p q = 2^2 := by simp [OMA.S_mo_182053.interval, p, q] <;> norm_num
  have h1 := hA p r (by simp [p, r]) (by rw [i1]; norm_num)
  have h2 := hA r q (by simp [r, q]) (by rw [i2]; norm_num)
  have h3 := hA p q (by simp [p, q]) (by rw [i3]; norm_num)
  rw [i1, Real.sqrt_sq (by norm_num)] at h1
  rw [i2, Real.sqrt_sq (by norm_num)] at h2
  rw [i3, Real.sqrt_sq (by norm_num)] at h3
  have : (2 : ℝ) ≤ 4/5 + 4/5 := by
    apply h3.2
    rintro _ ⟨f, hf, rfl⟩
    have a1 := h1.1 ⟨f, hf, rfl⟩
    have a2 := h2.1 ⟨f, hf, rfl⟩
    simp only at a1 a2 ⊢
    calc |f q - f p| = |(f q - f r) + (f r - f p)| := by ring_nf
      _ ≤ |f q - f r| + |f r - f p| := abs_add_le _ _
      _ ≤ 4/5 + 4/5 := add_le_add a2 a1
  norm_num at this
