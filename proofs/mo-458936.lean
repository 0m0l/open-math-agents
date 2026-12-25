import OMAStatements.S_mo_458936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458936.main := by
  refine ⟨?_, ?_, fun p a m N h ↦ ⟨(h.symm.pow_left a), by omega⟩⟩
  · intro G _ P I _ _ hPI
    let Q := I.map (QuotientGroup.mk' P)
    have hnorm : Q.Normal := ⟨fun y hy z ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P z
      rw [← hg]
      refine ⟨g * x * g⁻¹, ‹I.Normal›.conj_mem x hx g, ?_⟩
      simp [map_mul, map_inv]⟩
    let φ : (G ⧸ P) →* (G ⧸ I) := QuotientGroup.lift P (QuotientGroup.mk' I) (fun g hg ↦ by
      rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hPI hg)
    have hsurj : Function.Surjective φ := fun q ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective I q
      exact ⟨QuotientGroup.mk' P g, hg⟩
    have hker : φ.ker = Q := by
      ext q
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P q
      rw [← hg]
      simp only [MonoidHom.mem_ker, Q, Subgroup.mem_map]
      constructor
      · intro h0
        have hgI : g ∈ I := (QuotientGroup.eq_one_iff g).mp h0
        exact ⟨g, hgI, rfl⟩
      · rintro ⟨x, hxI, hxeq⟩
        have hdiff : x⁻¹ * g ∈ P := (QuotientGroup.eq).mp hxeq
        have hgI : g ∈ I := by
          have : g = x * (x⁻¹ * g) := by group
          rw [this]; exact I.mul_mem hxI (hPI hdiff)
        exact (QuotientGroup.eq_one_iff g).mpr hgI
    exact ⟨hnorm, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩⟩
  · intro G _ _ P I _ _ hPI
    have h1 : Nat.card (G ⧸ I) * Nat.card I = Nat.card G := by
      rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
    have h2 : Nat.card (I ⧸ P.subgroupOf I) * Nat.card (P.subgroupOf I) = Nat.card I := by
      rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
    have h3 : Nat.card (P.subgroupOf I) = Nat.card P := by
      let e : P.subgroupOf I ≃ P :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hPI hx⟩, hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Nat.card_congr e
    rw [h3] at h2
    calc Nat.card G = Nat.card (G ⧸ I) * Nat.card I := h1.symm
      _ = Nat.card (G ⧸ I) * (Nat.card (I ⧸ P.subgroupOf I) * Nat.card P) := by rw [← h2]
      _ = Nat.card P * Nat.card (I ⧸ P.subgroupOf I) * Nat.card (G ⧸ I) := by ring
