import OMAStatements.S_mo_59733
import Mathlib

namespace OMA_H_O
theorem key (N d e u v : ℤ) (hd : 0 < d) (he : 0 ≤ e) (h12 : 12 ∣ e)
    (h : OMA.S_mo_59733.NormalData N d e 0 0 u v) :
    (N = 3 ∧ d = 4 ∧ e = 24) ∨
        (N = 4 ∧ ((d = 4 ∧ e = 24) ∨ (d = 6 ∧ e = 24) ∨ (d = 10 ∧ e = 0))) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨rfl, hu, hv⟩ | ⟨rfl, hv⟩
  · left
    have h4 : d * (d - 4) = 0 := by rw [hu] at h1; linarith
    have h5 : d = 4 := by
      rcases mul_eq_zero.mp h4 with h | h <;> omega
    subst h5
    refine ⟨rfl, rfl, ?_⟩
    omega
  · right
    refine ⟨rfl, ?_⟩
    have h4 : e = d * (10 - d) := by rw [hv] at h2; linarith
    have h5 : d ≤ 10 := by
      by_contra hc
      push_neg at hc
      nlinarith
    clear h1 h2 hv
    interval_cases d <;> omega
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_59733.main := by
  intro N d e hd he h12
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, h⟩
    exact OMA_H_O.key N d e u v hd he h12 h
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨16, 0, by norm_num [OMA.S_mo_59733.NormalData]⟩
    · exact ⟨20, 16, by norm_num [OMA.S_mo_59733.NormalData]⟩
    · exact ⟨30, 36, by norm_num [OMA.S_mo_59733.NormalData]⟩
    · exact ⟨50, 100, by norm_num [OMA.S_mo_59733.NormalData]⟩
  · intro u v h h0 k m hk hm
    have h10 : d = 10 := by
      have := OMA_H_O.key N d e u v hd he h12 h
      omega
    rw [h10] at hm
    have hmp : 0 < m := by
      by_contra hc
      push_neg at hc
      nlinarith [sq_nonneg k]
    have hk3 : k ≤ 3 := by
      by_contra hc
      push_neg at hc
      nlinarith [sq_nonneg k]
    interval_cases k <;> omega
