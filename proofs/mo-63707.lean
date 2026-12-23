import OMAStatements.S_mo_63707
import Mathlib
/-- Minimality: j ≤ d+3 gives (j-1)(j-2) ≤ (d+2)(d+1) < 2g; the hyperelliptic bound is 2j ≥ 2g+2; Riemann–Roch values agree and differ by 2g-2. -/
theorem OMA.solution : type_of% @OMA.S_mo_63707.main := by
  intro d g P H f h hg hP hPb hH hf hh
  refine ⟨⟨hP, fun j hj => ?_⟩, fun j hj => ?_, fun m hm => ⟨?_, ?_⟩⟩
  · have := hPb j hj
    by_contra hlt
    push_neg at hlt
    have h1 : j - 1 ≤ d + 2 := by omega
    have h2 : j - 2 ≤ d + 1 := by omega
    have h3 : (j - 1) * (j - 2) ≤ (d + 2) * (d + 1) := Nat.mul_le_mul h1 h2
    nlinarith
  · obtain ⟨k, hk, hk2⟩ := hH j hj
    nlinarith
  · have := hf m hm; have := hh m hm; omega
  · have e1 := hf m hm
    have e2 := hf (m + 1) (by omega)
    have : (m + 1) * (2 * g - 2) = m * (2 * g - 2) + (2 * g - 2) := by ring
    omega
