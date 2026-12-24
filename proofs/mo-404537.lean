import OMAStatements.S_mo_404537
import Mathlib

open Matrix

private lemma preim (n : ℕ) (F : Type) [Field F] :
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range.comap ProjGenLinGroup.mk = (powMonoidHom n : Fˣ →* Fˣ).range.comap GeneralLinearGroup.det := by
  ext A
  change (∃ X, ProjectiveSpecialLinearGroup.toPGL X = ProjGenLinGroup.mk A) ↔ ∃ u : Fˣ, u ^ n = GeneralLinearGroup.det A
  constructor
  · rintro ⟨X, h⟩
    induction X using QuotientGroup.induction_on with
    | _ X =>
      obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp (ProjectiveSpecialLinearGroup.toPGL_mk X ▸ h)
      exact ⟨u, by simpa using congrArg GeneralLinearGroup.det hu⟩
  · rintro ⟨u, hu⟩
    let B := A * (GeneralLinearGroup.scalar (Fin n) u)⁻¹
    have hB : GeneralLinearGroup.det B = 1 := by simp [B, ← hu]
    let X : SpecialLinearGroup (Fin n) F := ⟨B.val, by simpa using congrArg Units.val hB⟩
    refine ⟨↑X, ?_⟩
    rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨u, ?_⟩
    have e : SpecialLinearGroup.toGL X = B := Units.ext rfl
    simp [e, B]

private lemma cyclic_index (n : ℕ) (G : Type) [CommGroup G] [Finite G] [IsCyclic G] : (powMonoidHom n : G →* G).range.index = n.gcd (Nat.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have h : (powMonoidHom n : G →* G).range = Subgroup.zpowers (g ^ n) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨k, rfl⟩ := hg y
      exact ⟨k, (map_zpow (powMonoidHom n) g k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨g ^ k, map_zpow (powMonoidHom n) g k⟩
  have he : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 hg
  have ho : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, he, Subgroup.card_top]
  have ht := (Subgroup.zpowers (g ^ n)).index_mul_card
  rw [Nat.card_zpowers, orderOf_pow, ho] at ht
  rw [h, Nat.gcd_comm]
  have hd := Nat.gcd_dvd_left (Nat.card G) n
  have hp : 0 < Nat.card G / (Nat.card G).gcd n := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hd) (Nat.gcd_pos_of_pos_left _ Nat.card_pos)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [ht, Nat.mul_div_cancel' hd]

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  classical
  intro n F _ _ hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Subgroup.index_comap_of_surjective _ ProjGenLinGroup.mk_surjective, preim, Subgroup.index_comap_of_surjective _ GeneralLinearGroup.det_surjective, cyclic_index]
  rw [Nat.card_eq_fintype_card, Fintype.card_units]
