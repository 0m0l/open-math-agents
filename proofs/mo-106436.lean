import OMAStatements.S_mo_106436
import Mathlib

universe u

open OMA.S_mo_106436

def OMA.PP (M : CrossedModule.{u}) : Prop :=
  (∀ a b : M.G ⧸ M.d.range, a * b = b * a) ∧
    (∀ (q : M.G ⧸ M.d.range) (x : M.d.ker), pi1Act M q x = x)

theorem OMA.key {A B : CrossedModule.{u}} (φ : Hom A B) (q : A.G ⧸ A.d.range) (x : A.d.ker) :
    kerMap φ (pi1Act A q x) = pi1Act B (cokerMap φ q) (kerMap φ x) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    exact φ.equivariant x.1 g

theorem OMA.inv {A B : CrossedModule.{u}} (φ : Hom A B) (h : IsQuasiIso φ) :
    OMA.PP A ↔ OMA.PP B := by
  obtain ⟨⟨ki, ks⟩, ⟨ci, cs⟩⟩ := h
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ?_, fun q x => ?_⟩
    · obtain ⟨a', rfl⟩ := cs a
      obtain ⟨b', rfl⟩ := cs b
      rw [← map_mul, ← map_mul, h1]
    · obtain ⟨q', rfl⟩ := cs q
      obtain ⟨x', rfl⟩ := ks x
      rw [← OMA.key, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ?_, fun q x => ?_⟩
    · apply ci
      rw [map_mul, map_mul, h1]
    · apply ki
      rw [OMA.key, h2]

theorem OMA.eqv {M₁ M₂ : CrossedModule.{u}} (h : QuasiIsoRelated M₁ M₂) :
    OMA.PP M₁ ↔ OMA.PP M₂ := by
  induction h with
  | rel A B hr =>
    obtain ⟨⟨φ, hφ⟩⟩ := hr
    exact OMA.inv φ hφ
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem OMA.qab (M : CrossedModule.{u}) (h : IsQuasiAbelian M) : OMA.PP M := by
  have cs := h.2.2
  refine ⟨fun a b => ?_, fun q x => ?_⟩
  · obtain ⟨a', rfl⟩ := cs a
    obtain ⟨b', rfl⟩ := cs b
    induction a' using QuotientGroup.induction_on with
    | H g1 =>
    induction b' using QuotientGroup.induction_on with
    | H g2 =>
    show ((g1.1 : M.G) : M.G ⧸ M.d.range) * ((g2.1 : M.G) : M.G ⧸ M.d.range) =
      ((g2.1 : M.G) : M.G ⧸ M.d.range) * ((g1.1 : M.G) : M.G ⧸ M.d.range)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, g2.2.1 g1.1]
  · obtain ⟨q', rfl⟩ := cs q
    induction q' using QuotientGroup.induction_on with
    | H g =>
    apply Subtype.ext
    exact g.2.2 x.1

theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  intro M₁ M₂ h1 h2
  exact (OMA.eqv h1).2 (OMA.qab M₂ h2)
