import OMAStatements.S_arxiv_1906_03122
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1906_03122

theorem p1 (G : Type) [Group G] (Gu Gs Gr : Subgroup G) (ΛG ΛGs : Set G)
    (h0 : Gu ⊓ Gs = ⊥)
    (h1 : ∀ x ∈ Gr, ∃ u ∈ (Gu ⊓ Gr : Subgroup G), ∃ s ∈ (Gs ⊓ Gr : Subgroup G), x = u * s)
    (h2 : ∀ x ∈ Gr, ∃ s ∈ (Gs ⊓ Gr : Subgroup G), ∃ u ∈ (Gu ⊓ Gr : Subgroup G), x = s * u)
    (h3 : ΛG ⊆ setMul (setMul (Gr : Set G) ΛGs) (Gr : Set G))
    (h4 : (Gs : Set G) = setMul (setMul ((Gs ⊓ Gr : Subgroup G) : Set G) ΛGs)
      ((Gs ⊓ Gr : Subgroup G) : Set G)) :
    setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) ⊆
      setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
        ((Gu ⊓ Gr : Subgroup G) : Set G) ∧
    (setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) = Set.univ → Gu ≤ Gr) := by
  have hL : ∀ l ∈ ΛGs, l ∈ Gs := by
    intro l hl
    have : l ∈ (Gs : Set G) := by
      rw [h4]
      exact ⟨1 * l, ⟨1, one_mem _, l, hl, rfl⟩, 1, one_mem _, by simp⟩
    exact this
  have main : setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) ⊆
      setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
        ((Gu ⊓ Gr : Subgroup G) : Set G) := by
    rintro x ⟨y, ⟨a, ha, l, hl, rfl⟩, b, hb, rfl⟩
    obtain ⟨z, ⟨c, hc, m, hm, rfl⟩, d, hd, rfl⟩ := h3 hl
    obtain ⟨u, hu, s, hs, e1⟩ := h1 (a * c) (mul_mem ha hc)
    obtain ⟨s', hs', u', hu', e2⟩ := h2 (d * b) (mul_mem hd hb)
    refine ⟨u * (s * m * s'), ⟨u, hu, _, ?_, rfl⟩, u', hu', ?_⟩
    · exact mul_mem (mul_mem (Subgroup.mem_inf.1 hs).1 (hL m hm)) (Subgroup.mem_inf.1 hs').1
    · calc a * (c * m * d) * b = (a * c) * m * (d * b) := by group
        _ = u * (s * m * s') * u' := by rw [e1, e2]; group
  refine ⟨main, fun hu y hy => ?_⟩
  have hy' : y ∈ setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) := by rw [hu]; trivial
  obtain ⟨z, ⟨u, hu1, t, ht, rfl⟩, u', hu2, e⟩ := main hy'
  have hu1' := Subgroup.mem_inf.1 hu1
  have hu2' := Subgroup.mem_inf.1 hu2
  have htu : t ∈ Gu := by
    have : t = u⁻¹ * y * u'⁻¹ := by rw [e]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem hu1'.1) hy) (inv_mem hu2'.1)
  have : t ∈ Gu ⊓ Gs := ⟨htu, ht⟩
  rw [h0, Subgroup.mem_bot] at this
  rw [e, this, mul_one]
  exact mul_mem hu1'.2 hu2'.2

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_03122.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ Gu Gs Gr ΛG ΛGs _ h0 h1 h2 h3 h4
    exact OMA_H_S.p1 G Gu Gs Gr ΛG ΛGs h0 h1 h2 h3 h4
  · rintro K _ R n ⟨x, hx⟩ h
    rcases Nat.eq_zero_or_pos n with h' | h'
    · exact h'
    · exact absurd (h (fun _ => x) ⟨0, h'⟩) hx
  · intro borel a b d₁ d₂ h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp [borel, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    rw [h00, h11] at h01
    have : ((2 * (a + b) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast; linarith
    have := Int.cast_injective this
    omega
  · intro G _ Gu Gs Gr ΛG ΛGs K _ R n e _ h0 h1 h2 h3 h4 hu ⟨x, hx⟩ he
    have hle := (OMA_H_S.p1 G Gu Gs Gr ΛG ΛGs h0 h1 h2 h3 h4).2 hu
    rcases Nat.eq_zero_or_pos n with h' | h'
    · exact h'
    · exact absurd ((he (fun _ => x)).1 (hle (e _).2) ⟨0, h'⟩) hx
  · intro R K _ _ _ ι m N π g g₀ B D _ hπ hB hD
    set M : Matrix (Fin m) (Fin m) R := 1 - π • (D * B) with hM
    have hdet : IsUnit M.det := by
      have hr : IsLocalRing.residue R π = 0 :=
        (IsLocalRing.residue_eq_zero_iff π).2 ((IsLocalRing.mem_maximalIdeal π).2 hπ)
      have h1 : (IsLocalRing.residue R).mapMatrix M = 1 := by
        ext i j
        simp [hM, hr, Matrix.one_apply, apply_ite (IsLocalRing.residue R)]
      have h2 : IsLocalRing.residue R M.det = 1 := by
        rw [RingHom.map_det, h1, Matrix.det_one]
      by_contra hc
      have := (IsLocalRing.residue_eq_zero_iff M.det).2 ((IsLocalRing.mem_maximalIdeal _).2 hc)
      rw [this] at h2
      exact zero_ne_one h2
    have hMmap : ι.mapMatrix M = (g₀ * g⁻¹ : GL (Fin m) K).val := by
      have h1 : ι.mapMatrix (π • (D * B)) = ι π • (D.map ι * B.map ι) := by
        ext i j
        simp [Matrix.mul_apply, Finset.mul_sum]
      have h2 : ι π • (D.map ι * B.map ι) = (g.val - g₀.val) * (g⁻¹ : GL (Fin m) K).val := by
        rw [hB, ← hD, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ']
      rw [hM, map_sub, map_one, h1, h2, sub_mul, Units.mul_inv, sub_sub_cancel, Units.val_mul]
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).2 hdet
    refine ⟨u⁻¹, ?_⟩
    have h3 : Units.map (ι.mapMatrix : Matrix (Fin m) (Fin m) R →+* _).toMonoidHom u
        = g₀ * g⁻¹ := by
      apply Units.ext
      simp only [Units.coe_map]
      change ι.mapMatrix u.val = _
      rw [hu, hMmap]
    have h4 := congrArg (fun z : GL (Fin m) K => (z⁻¹).val) h3
    simp only [mul_inv_rev, inv_inv] at h4
    exact h4
