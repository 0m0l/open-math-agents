import OMAStatements.S_arxiv_2002_10323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323.main := by
  intro G _ φ hB
  have hD : ∀ g h : G, |φ g + φ h - φ (g * h)| ≤ OMA.S_arxiv_2002_10323.defect φ :=
    fun g h => le_ciSup hB (g, h)
  have hD0 : 0 ≤ OMA.S_arxiv_2002_10323.defect φ := le_trans (abs_nonneg _) (hD 1 1)
  have comm : ∀ g h : G, |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * OMA.S_arxiv_2002_10323.defect φ := by
    intro g h
    have h1 := hD (g * h * g⁻¹ * h⁻¹) (h * g)
    have h2 := hD g h
    have h3 := hD h g
    have e : g * h * g⁻¹ * h⁻¹ * (h * g) = g * h := by group
    rw [e] at h1
    rw [abs_le] at *
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    obtain ⟨c1, c2⟩ := h3
    constructor <;> linarith
  refine ⟨?_, fun _ g h => comm g h, fun g h => ?_⟩
  · intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      by_cases ht : t = []
      · subst ht; simp
      · have := ih ht
        have h1 := hD a t.prod
        have hl : (((a :: t).length : ℕ) : ℝ) - 1 = ((t.length : ℕ) : ℝ) - 1 + 1 := by
          simp
        rw [hl]
        simp only [List.map_cons, List.sum_cons, List.prod_cons]
        rw [abs_le] at *
        obtain ⟨a1, a2⟩ := this
        obtain ⟨b1, b2⟩ := h1
        constructor <;> nlinarith
  · have := comm g h
    linarith
