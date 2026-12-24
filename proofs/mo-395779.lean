import OMAStatements.S_mo_395779

open OMA.S_mo_395779
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_395779.main := by
  intro G _ _ p _ P hTI
  classical
  have uniqueSylow (A B : Sylow p G) (x : G) (hx : x ≠ 1)
      (ha : x ∈ A) (hb : x ∈ B) : A = B := by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P A
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P B
    have hP := hTI (h⁻¹ * g)
    rcases hP with hn | hd
    · have he : (h⁻¹ * g) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr hn
      calc
        h • P = h • ((h⁻¹ * g) • P) := congrArg (h • ·) he.symm
        _ = g • P := by rw [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
    · change (P : Subgroup G) ⊓ (MulAut.conj (h⁻¹ * g) • (P : Subgroup G)) = ⊥ at hd
      have he : h • ((h⁻¹ * g) • P) = g • P := by
        rw [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
      have hbot : ((h • P : Sylow p G) : Subgroup G) ⊓
          ((g • P : Sylow p G) : Subgroup G) = ⊥ := by
        rw [← he, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul,
          Sylow.coe_subgroup_smul, ← Subgroup.smul_inf, hd, Subgroup.smul_bot]
      have hm : x ∈ ((h • P : Sylow p G) : Subgroup G) ⊓
          ((g • P : Sylow p G) : Subgroup G) := ⟨ha, hb⟩
      rw [hbot] at hm
      exact (hx (Subgroup.mem_bot.mp hm)).elim
  let Fiber (A : Sylow p G) := {a : A // a ≠ 1}
  let Elements := {x : G // x ≠ 1 ∧ ∃ k : ℕ, x ^ (p ^ k) = 1}
  let f : (Σ A, Fiber A) → Elements := fun ⟨A, a⟩ =>
    ⟨a.val.val, fun h => a.property (Subtype.ext h), by
      obtain ⟨k, hk⟩ := A.isPGroup' a.val
      exact ⟨k, by simpa using congrArg (fun z : A => z.val) hk⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨A, a⟩ ⟨B, b⟩ hab
      have hv : a.val.val = b.val.val := congrArg Subtype.val hab
      have hAB : A = B :=
        uniqueSylow A B _ (fun h => a.property (Subtype.ext h)) a.val.property
          (hv.symm ▸ b.val.property)
      subst B
      have he : a = b := Subtype.ext (Subtype.ext hv)
      rw [he]
    · intro x
      obtain ⟨k, hk⟩ := x.property.2
      have hZ : IsPGroup p (Subgroup.zpowers x.val) :=
        IsPGroup.of_card_dvd_pow ((Nat.card_zpowers x.val).symm ▸ orderOf_dvd_of_pow_eq_one hk)
      obtain ⟨A, hA⟩ := hZ.exists_le_sylow
      exact ⟨⟨A, ⟨⟨x.val, Subgroup.zpowers_le.mp hA⟩,
        fun h => x.property.1 (congrArg Subtype.val h)⟩⟩, Subtype.ext rfl⟩
  let e (A : Sylow p G) : Fiber A ≃ Fiber P :=
    (A.equiv P).toEquiv.subtypeEquiv fun a => by
      change a ≠ 1 ↔ (A.equiv P) a ≠ 1
      rw [← map_one (A.equiv P), (A.equiv P).injective.ne_iff]
  have hc : Nat.card (Fiber P) = Nat.card P - 1 := by
    letI := Fintype.ofFinite P
    change Nat.card {a : P // a ≠ 1} = Nat.card P - 1
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact congrArg (fun n : ℕ => n - 1) (Fintype.card_congr (Equiv.refl _))
  change Nat.card Elements = _
  calc
    Nat.card Elements = Nat.card (Σ A, Fiber A) := Nat.card_congr (Equiv.ofBijective f hf).symm
    _ = Nat.card (Sylow p G × Fiber P) := Nat.card_congr (Equiv.sigmaEquivProdOfEquiv e)
    _ = _ := by rw [Nat.card_prod, P.card_eq_index_normalizer, hc]
