import OMAStatements.S_mo_142138
import Mathlib
theorem mo142138_part1 (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) : OMA.S_mo_142138.PreservesQ g ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∀ v, g v = (s * v.1, t * v.2) := by
  constructor
  · intro h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [OMA.S_mo_142138.q] at h1 h2
    set a := (g (1, 0)).1
    set c := (g (1, 0)).2
    set b := (g (0, 1)).1
    set d := (g (0, 1)).2
    have e1 : (a - c) * (a + c) = 1 := by linear_combination h1
    have e2 : (d - b) * (d + b) = 1 := by linear_combination -h2
    have r1 := Int.eq_one_or_neg_one_of_mul_eq_one' e1
    have r2 := Int.eq_one_or_neg_one_of_mul_eq_one' e2
    refine ⟨a, d, by omega, by omega, fun v => ?_⟩
    have hv : v = v.1 • ((1 : ℤ), (0 : ℤ)) + v.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    have hc : c = 0 := by omega
    have hb : b = 0 := by omega
    rw [hv, map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.smul_mk]
      change v.1 * a + v.2 * b = a * (v.1 * 1 + v.2 * 0)
      rw [hb]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
      change v.1 * c + v.2 * d = d * (v.1 * 0 + v.2 * 1)
      rw [hc]; ring
  · rintro ⟨s, t, hs, ht, hg⟩ v
    rw [hg]
    simp only [OMA.S_mo_142138.q]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_142138.main := by
  refine ⟨mo142138_part1, fun V g => ?_⟩
  constructor
  · rintro ⟨hp, hV⟩
    obtain ⟨s, t, hs, ht, hg⟩ := (mo142138_part1 g).mp hp
    exact ⟨s, t, hs, ht, hg, fun v hv => hg v ▸ (hV v).mp hv⟩
  · rintro ⟨s, t, hs, ht, hg, hV⟩
    refine ⟨(mo142138_part1 g).mpr ⟨s, t, hs, ht, hg⟩, fun v => ⟨fun hv => hg v ▸ hV v hv, fun hv => ?_⟩⟩
    rw [hg] at hv
    have := hV _ hv
    have e : (s * (s * v.1), t * (t * v.2)) = v := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ext <;> simp
    rwa [e] at this
