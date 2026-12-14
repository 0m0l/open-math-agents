import OMAStatements.S_mo_376469

open OMA.S_mo_376469

namespace OMA.P_mo_376469

lemma hyp (v : ℂ × ℂ × ℂ × ℂ) : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
    orbit v ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0} := by
  by_cases h : v.2.2.1 = 0 ∧ v.2.2.2 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    rintro w ⟨g, c, _, rfl⟩
    simp [act, h.1]
  · refine ⟨v.2.2.2, -v.2.2.1, ?_, ?_⟩
    · by_contra hc
      push_neg at hc
      exact h ⟨neg_eq_zero.mp hc.2, hc.1⟩
    · rintro w ⟨g, c, _, rfl⟩
      simp only [act, Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

lemma notopen (U : Set (ℂ × ℂ × ℂ × ℂ)) (hU : IsOpen U) (v : ℂ × ℂ × ℂ × ℂ) (hv : v ∈ U)
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) (hsub : U ⊆ {w | a * w.2.2.1 + b * w.2.2.2 = 0}) :
    False := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℂ, a * p + b * q ≠ 0 := by
    rcases hab with ha | hb
    · exact ⟨1, 0, by simpa using ha⟩
    · exact ⟨0, 1, by simpa using hb⟩
  let φ : ℂ → ℂ × ℂ × ℂ × ℂ := fun s =>
    (v.1, v.2.1, v.2.2.1 + p * s, v.2.2.2 + q * s)
  have hφ : Continuous φ := by fun_prop
  have hW : IsOpen (φ ⁻¹' U) := hU.preimage hφ
  have h0 : φ 0 ∈ U := by
    have : φ 0 = v := by simp [φ]
    rw [this]; exact hv
  have hz : φ ⁻¹' U = {0} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hs
      have h1 := hsub hs
      have h2 := hsub h0
      simp only [Set.mem_setOf_eq, φ] at h1 h2
      have : (a * p + b * q) * s = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpq
      · exact h
    · rintro rfl; exact h0
  rw [hz] at hW
  exact not_isOpen_singleton (0 : ℂ) hW

end OMA.P_mo_376469

theorem OMA.solution : type_of% @OMA.S_mo_376469.main := by
  intro v _
  obtain ⟨a, b, hab, hsub⟩ := OMA.P_mo_376469.hyp v
  refine ⟨⟨a, b, hab, hsub⟩, ?_⟩
  intro hU
  have hv : v ∈ orbit v := by
    refine ⟨1, 1, one_ne_zero, ?_⟩
    simp [act]
  exact OMA.P_mo_376469.notopen _ hU v hv a b hab hsub
