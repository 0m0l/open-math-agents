import OMAStatements.S_mo_512356
namespace OMA.P_mo_512356
open OMA.S_mo_512356
theorem chart_ext {A : Type} (p q : Chart A) (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by
  cases p; cases q; simp_all

theorem part1 (A : Type) (z : A) (mul : A → A → A) (p q : Chart A) :
    glue z mul p q ↔ ∃ a, mul a a = z ∧ p = constantChart z a ∧ q = constantChart z a := by
  constructor
  · rintro ⟨_, _, hpx, hqx, hqy, hpy⟩
    have h0 : q.x 0 = p.x 0 := by simpa using (hpx 0).symm
    refine ⟨p.x 0, ?_, ?_, ?_⟩
    · simpa using hpy 0
    · apply chart_ext
      · funext i; rcases i with _ | i
        · simp [constantChart]
        · simpa [constantChart] using hpx (i + 1)
      · funext i; simpa [constantChart] using hpy (i + 1)
    · apply chart_ext
      · funext i; rcases i with _ | i
        · simpa [constantChart] using h0
        · simpa [constantChart] using hqx i
      · funext i; simpa [constantChart] using hqy i
  · rintro ⟨a, ha, rfl, rfl⟩
    refine ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, ?_, ?_, ?_, ?_⟩
    · have : i ≠ 0 := by omega
      simp [constantChart, this]
    · have : i ≠ 0 := by omega
      simp [constantChart, this]
    · intro i; simp [constantChart]
    · intro i; simp [constantChart]
    · intro i; simp [constantChart]
    · intro i; rcases i with _ | i
      · simpa [constantChart] using ha
      · simp [constantChart]
end OMA.P_mo_512356

/-- Unwind `glue` coefficientwise to constant charts with `a*a = 0`; over dual numbers take
`a = (0, u)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_512356.main := by
  refine ⟨OMA.P_mo_512356.part1, ?_⟩
  intro A z u add mul hu hzz hmzz hzu huz
  refine ⟨OMA.S_mo_512356.constantChart (z, z) (z, u), ?_, ?_⟩
  · rw [OMA.P_mo_512356.part1]
    refine ⟨(z, u), ?_, rfl, rfl⟩
    simp [OMA.S_mo_512356.dualMul, hmzz, hzu, huz, hzz]
  · simp [OMA.S_mo_512356.constantChart, hu]
