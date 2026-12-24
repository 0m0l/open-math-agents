import OMAStatements.S_mo_244041
namespace OMA.P_mo_244041
open OMA.S_mo_244041

theorem inter_iff (k : ℤ) (J : Fin 4 → ℤ) : intersects k J ↔ J = ![1, -k, 1, 0] := by
  constructor
  · rintro ⟨h0, h2, h3, h⟩
    have := h (0, 1)
    simp [Fin.sum_univ_four, pair, ray, h0, h2, h3] at this
    funext i
    fin_cases i <;> simp [h0, h2, h3] <;> linarith
  · rintro rfl
    refine ⟨rfl, rfl, rfl, fun m => ?_⟩
    simp [Fin.sum_univ_four, pair, ray]
    ring

theorem weak_eq (k : ℤ) : weakData k = ({(0, 0)}, 1) := by
  simp only [weakData, Prod.mk.injEq, and_true]
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h3 := h 3 (by decide)
    simp [pair, ray] at h0 h3
    exact Prod.ext h0 h3
  · rintro rfl i _
    simp [pair]

end OMA.P_mo_244041

/-- Direct computation: the fan is complete and unimodular, the weak data is independent of k, while the intersection number J 1 = -k depends on k. -/
theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  refine ⟨fun k => ⟨?_, ?_, OMA.P_mo_244041.weak_eq k, OMA.P_mo_244041.inter_iff k, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [OMA.S_mo_244041.det2, OMA.S_mo_244041.ray]
  · intro x y
    rcases le_or_gt 0 x with hx | hx
    · rcases le_or_gt 0 y with hy | hy
      · exact ⟨0, x, y, hx, hy, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
      · exact ⟨3, -y, x, by linarith, hx, by simp [OMA.S_mo_244041.ray], by simp [OMA.S_mo_244041.ray]⟩
    · rcases le_or_gt 0 (y + x * k) with hy | hy
      · exact ⟨1, y + x * k, -x, hy, by linarith, by simp [OMA.S_mo_244041.ray],
          by simp [OMA.S_mo_244041.ray]⟩
      · exact ⟨2, -x, -x * k - y, by linarith, by linarith, by simp [OMA.S_mo_244041.ray],
          by simp [OMA.S_mo_244041.ray]⟩
  · intro J hJ hk n m hsum
    rw [OMA.P_mo_244041.inter_iff] at hJ
    subst hJ
    have : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg (fun i _ => by positivity)
    simp at hsum
    linarith
  · rintro ⟨rule, h⟩
    have h1 := h 1 one_pos _ ((OMA.P_mo_244041.inter_iff 1 _).mpr rfl)
    have h2 := h 2 two_pos _ ((OMA.P_mo_244041.inter_iff 2 _).mpr rfl)
    rw [OMA.P_mo_244041.weak_eq] at h1 h2
    simp at h1 h2
    rw [h1] at h2
    norm_num at h2
