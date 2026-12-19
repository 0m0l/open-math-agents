import OMAStatements.S_arxiv_2002_11999
import Mathlib

open OMA.S_arxiv_2002_11999

def OMA.P2002.g (b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min p.1 p.2, (if p.1 ≤ p.2 then p.2 - p.1 else b + p.1 - 2 * p.2), min p.1 p.2)

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  have himg : criticalPoints a b =
      (OMA.P2002.g b) '' ((Set.Iic a) ×ˢ (Set.Iic b)) := by
    ext ⟨i, k, j⟩
    simp only [criticalPoints, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Iic,
      Prod.exists, OMA.P2002.g, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj, hs, rfl⟩
      by_cases hk : k ≤ b - i
      · refine ⟨i, i + k, ⟨hi, by omega⟩, ?_, ?_, ?_⟩
        · omega
        · rw [if_pos (by omega)]; omega
        · omega
      · refine ⟨k + 2 * i - b, i, ⟨by omega, hj⟩, ?_, ?_, ?_⟩
        · omega
        · rw [if_neg (by omega)]; omega
        · omega
    · rintro ⟨x, y, ⟨hx, hy⟩, h1, h2, h3⟩
      split_ifs at h2 with hxy <;> omega
  have hinj : Set.InjOn (OMA.P2002.g b) ((Set.Iic a) ×ˢ (Set.Iic b)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
    simp only [OMA.P2002.g, Prod.mk.injEq, Set.mem_Iic] at h hx hy hx' hy'
    obtain ⟨h1, h2, _⟩ := h
    split_ifs at h2 <;> ext <;> simp only <;> omega
  rw [himg, Set.ncard_image_of_injOn hinj, Set.ncard_prod]
  simp [Set.ncard_eq_toFinset_card']
