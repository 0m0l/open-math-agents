import OMAStatements.S_mo_336160
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_336160.Helpers

private def det3 (m11 m12 m13 m21 m22 m23 m31 m32 m33 : Rat) : Rat :=
  m11 * (m22 * m33 - m23 * m32) -
  m12 * (m21 * m33 - m23 * m31) +
  m13 * (m21 * m32 - m22 * m31)

private lemma det3_rank2 (a1 b1 a2 b2 a3 b3 x1 x2 y1 y2 z1 z2 : Rat) :
    det3
      (a1 * x1 + b1 * x2) (a1 * y1 + b1 * y2) (a1 * z1 + b1 * z2)
      (a2 * x1 + b2 * x2) (a2 * y1 + b2 * y2) (a2 * z1 + b2 * z2)
      (a3 * x1 + b3 * x2) (a3 * y1 + b3 * y2) (a3 * z1 + b3 * z2) = 0 := by
  unfold det3
  ring

private lemma cone_second_eq_zero {x y z : Rat} (h : onCone (x, y, z))
    (hx : x = 0) : y = 0 := by
  change x * z = y * y at h
  exact mul_self_eq_zero.mp (by rw [← h, hx, zero_mul])

private lemma part1 :
    (∀ u s : Rat, onCone (chart0 u s)) ∧
    (∀ r w : Rat, onCone (chart1 r w)) ∧
    (∀ u s : Rat, s ≠ 0 →
      glue10 (glue01 u s).1 (glue01 u s).2 = (u, s) ∧
      chart1 (glue01 u s).1 (glue01 u s).2 = chart0 u s) ∧
    (∀ r w : Rat, r ≠ 0 →
      glue01 (glue10 r w).1 (glue10 r w).2 = (r, w) ∧
      chart0 (glue10 r w).1 (glue10 r w).2 = chart1 r w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u s
    simp only [onCone, chart0]
    ring
  · intro r w
    simp only [onCone, chart1]
    ring
  · intro u s hs
    simp only [glue01, glue10, chart1, chart0, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, trivial⟩ <;> field_simp [hs] <;> ring
  · intro r w hr
    simp only [glue10, glue01, chart0, chart1, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, trivial, ?_, ?_⟩ <;> field_simp [hr] <;> ring

private lemma part2 :
    (∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
      (p.1 ≠ 0 ∧ ∀ u s : Rat, chart0 u s = p ↔ u = p.1 ∧ s = p.2.1 / p.1) ∨
      (p.2.2 ≠ 0 ∧ ∀ r w : Rat, chart1 r w = p ↔ r = p.2.1 / p.2.2 ∧ w = p.2.2)) ∧
    (∀ u s : Rat, chart0 u s = (0, 0, 0) ↔ u = 0) ∧
    (∀ r w : Rat, chart1 r w = (0, 0, 0) ↔ w = 0) ∧
    (chart0 0 0 = (0, 0, 0) ∧ chart0 0 1 = (0, 0, 0) ∧
      ∀ t : Rat, t ≠ 0 → ∀ u s : Rat, chart0 u s = (t, 0, 0) → u = t ∧ s = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ hcone hne
    change x * z = y * y at hcone
    by_cases hx : x = 0
    · have hy := cone_second_eq_zero hcone hx
      have hz : z ≠ 0 := by
        intro hz
        exact hne (by simp [hx, hy, hz])
      right
      refine ⟨hz, fun r w => ?_⟩
      simp only [chart1, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h2, rfl⟩
        exact ⟨(eq_div_iff hz).2 h2, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, ?_, rfl⟩
        · field_simp [hz]
          simpa only [pow_two, mul_comm] using hcone.symm
        · field_simp [hz]
    · left
      refine ⟨hx, fun u s => ?_⟩
      simp only [chart0, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h2, _⟩
        exact ⟨rfl, (eq_div_iff hx).2 (by simpa only [mul_comm] using h2)⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_, ?_⟩
        · field_simp [hx]
        · field_simp [hx]
          simpa only [pow_two, mul_comm] using hcone.symm
  · intro u s
    simp only [chart0, Prod.mk.injEq]
    constructor
    · exact And.left
    · rintro rfl
      simp
  · intro r w
    simp only [chart1, Prod.mk.injEq]
    constructor
    · exact fun h => h.2.2
    · rintro rfl
      simp
  · refine ⟨by simp [chart0], by simp [chart0], ?_⟩
    intro t ht u s h
    simp only [chart0, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h2, _⟩
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left ht⟩

private lemma part3 :
    (∀ v : Rat × Rat × Rat, isTangent (0, 0, 0) v) ∧
    (∀ v1 v2 : Rat × Rat × Rat, ∃ w : Rat × Rat × Rat,
      ∀ c1 c2 : Rat,
        (c1 * v1.1 + c2 * v2.1,
         c1 * v1.2.1 + c2 * v2.2.1,
         c1 * v1.2.2 + c2 * v2.2.2) ≠ w) ∧
    (∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
      ∃ v : Rat × Rat × Rat, ¬ isTangent p v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [isTangent, coneGrad]
  · intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩
    by_contra h
    push Not at h
    obtain ⟨a1, b1, h1⟩ := h (1, 0, 0)
    obtain ⟨a2, b2, h2⟩ := h (0, 1, 0)
    obtain ⟨a3, b3, h3⟩ := h (0, 0, 1)
    simp only [Prod.mk.injEq] at h1 h2 h3
    have hd := det3_rank2 a1 b1 a2 b2 a3 b3 x1 x2 y1 y2 z1 z2
    rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2] at hd
    norm_num [det3] at hd
  · rintro ⟨x, y, z⟩ hcone hne
    by_cases hz : z = 0
    · by_cases hx : x = 0
      · have hy := cone_second_eq_zero hcone hx
        exact (hne (by simp [hx, hy, hz])).elim
      · exact ⟨(0, 0, 1), by simp [isTangent, coneGrad, hx]⟩
    · exact ⟨(1, 0, 0), by simp [isTangent, coneGrad, hz]⟩

private lemma part4 :
    ∀ dX r df dimW edimW dimY edimY : Nat,
      dimW = dX + r →
      edimW ≤ dX + r →
      dimW = dimY + df →
      edimW = edimY + df →
      edimY ≤ dimY := by
  omega

end OMA.S_mo_336160.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_336160.main :=
  ⟨OMA.S_mo_336160.Helpers.part1,
   OMA.S_mo_336160.Helpers.part2,
   OMA.S_mo_336160.Helpers.part3,
   OMA.S_mo_336160.Helpers.part4⟩
