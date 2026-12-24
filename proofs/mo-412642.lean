import OMAStatements.S_mo_412642
import Mathlib
open OMA.S_mo_412642
theorem OMA.solution : type_of% @OMA.S_mo_412642.main := by
  intro G _ H K B x y _ _
  let P (b : G) : (G ⧸ H) × (G ⧸ K) := ((1 : G), (x * b * y⁻¹ : G))
  have E (b b' : G) : MulAction.orbit G (P b') = MulAction.orbit G (P b) ↔ b' ∈ dc H K x y b := by
    rw [MulAction.orbit_eq_iff]
    simp only [MulAction.mem_orbit_iff, P, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, Prod.mk.injEq, QuotientGroup.eq]
    constructor
    · rintro ⟨g, h1, h2⟩; exact ⟨g, by simpa using h1, _, h2, by group⟩
    · rintro ⟨h, hh, k, hk, rfl⟩; exact ⟨h, by simpa using hh, by convert hk using 1; group⟩
  have D (b b' : G) : dc H K x y b' = dc H K x y b ↔ b' ∈ dc H K x y b := by
    refine ⟨fun h => h ▸ ⟨1, H.one_mem, 1, K.one_mem, by group⟩, ?_⟩
    rintro ⟨h, hh, k, hk, rfl⟩
    ext g; constructor
    · rintro ⟨h2, hh2, k2, hk2, rfl⟩; exact ⟨h2 * h, H.mul_mem hh2 hh, k * k2, K.mul_mem hk hk2, by group⟩
    · rintro ⟨h2, hh2, k2, hk2, rfl⟩; exact ⟨h2 * h⁻¹, H.mul_mem hh2 (H.inv_mem hh), k⁻¹ * k2, K.mul_mem (K.inv_mem hk) hk2, by group⟩
  have F (b : G) (S : Set G) (hS : ∃ b' ∈ B, S = dc H K x y b') (h : S = dc H K x y b) : MulAction.orbit G (P hS.choose) = MulAction.orbit G (P b) :=
    (E _ _).2 ((D _ _).1 (hS.choose_spec.2.symm.trans h))
  refine ⟨fun S => ⟨_, P S.2.choose, ⟨1, x * S.2.choose * y⁻¹, rfl, by convert S.2.choose_spec.1 using 1; group⟩, rfl⟩, ⟨fun ⟨S, h1⟩ ⟨T, h2⟩ he => Subtype.ext ?_, ?_⟩, fun b hb => F b _ ⟨b, hb, rfl⟩ rfl⟩
  · rintro ⟨O, _, ⟨a, c, rfl, hb⟩, rfl⟩
    refine ⟨⟨_, _, hb, rfl⟩, Subtype.ext ((F _ _ _ rfl).trans ?_)⟩
    rw [← MulAction.orbit_smul a]
    congr 1
    simp [P, mul_assoc]
  · exact h1.choose_spec.2.trans (((D _ _).2 ((E _ _).1 (congrArg Subtype.val he))).trans h2.choose_spec.2.symm)
