import OMAStatements.S_mo_238715
import Mathlib

namespace OMA.P_mo_238715

open OMA.S_mo_238715

variable {G : Type*} [Group G] {A : Subgroup ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem cocycle_left (α : G → G → A) (hα : IsCocycle α) (g : G) :
    α 1 g = α 1 1 := by
  have h := hα 1 1 g
  simp only [one_mul] at h
  exact (mul_right_cancel h).symm

private theorem cocycle_right (α : G → G → A) (hα : IsCocycle α) (g : G) :
    α g 1 = α 1 1 := by
  have h := hα g 1 1
  simp only [mul_one] at h
  exact mul_right_cancel h

section Extension

variable (α : G → G → A) [Fact (IsCocycle α)]

private theorem central_mul_section (a : A) (g : G) :
    central α a * representative α g = ⟨a, g⟩ := by
  change (⟨a * (α 1 1)⁻¹ * 1 * α 1 g, 1 * g⟩ : Extension α) = ⟨a, g⟩
  simp [cocycle_left α Fact.out, mul_assoc]

private theorem central_mul_comm (a : A) (x : Extension α) :
    central α a * x = x * central α a := by
  rcases x with ⟨b, g⟩
  change (⟨a * (α 1 1)⁻¹ * b * α 1 g, 1 * g⟩ : Extension α) =
    ⟨b * (a * (α 1 1)⁻¹) * α g 1, g * 1⟩
  rw [cocycle_left α Fact.out g, cocycle_right α Fact.out g, one_mul, mul_one g,
    mul_comm (a * (α 1 1)⁻¹) b]

private theorem section_mul (g h : G) :
    representative α g * representative α h = central α (α g h) * representative α (g * h) := by
  rw [central_mul_section α]
  change (⟨1 * 1 * α g h, g * h⟩ : Extension α) = ⟨α g h, g * h⟩
  simp

end Extension

private theorem scalar_val (a : A) :
    (scalar (V := V) a).val = (a.val : ℂ) • (1 : Module.End ℂ V) :=
  Algebra.algebraMap_eq_smul_one _

private theorem scalar_apply (a : A) (v : V) :
    (scalar a).val v = (a.val : ℂ) • v := by
  rw [scalar_val]
  rfl

private theorem scalar_one : scalar (V := V) (1 : A) = 1 := by
  apply Units.ext
  exact map_one (algebraMap ℂ (Module.End ℂ V))

private theorem scalar_mul (a b : A) :
    scalar (V := V) (a * b) = scalar a * scalar b := by
  apply Units.ext
  exact map_mul (algebraMap ℂ (Module.End ℂ V)) (a.val : ℂ) (b.val : ℂ)

private theorem scalar_mul_comm (a : A) (T : (Module.End ℂ V)ˣ) :
    scalar a * T = T * scalar a := by
  apply Units.ext
  exact Algebra.commutes (a.val : ℂ) T.val

section Characters

variable (α : G → G → A) [Fact (IsCocycle α)]

private theorem irreducible_iff_restrict (R : Extension α →* (Module.End ℂ V)ˣ)
    (hcentral : ∀ a : A, R (central α a) = scalar a) :
    IsIrreducibleRepresentation (fun g : G => R (representative α g)) ↔ IsIrreducibleRepresentation R := by
  constructor
  · intro h W hW
    exact h W (fun g => hW (representative α g))
  · intro h W hW
    apply h W
    rintro ⟨a, g⟩ v hv
    rw [← central_mul_section α a g, map_mul, hcentral]
    change (scalar a).val ((R (representative α g)).val v) ∈ W
    rw [scalar_apply]
    exact W.smul_mem _ (hW g v hv)

private theorem scalar_of_character [FiniteDimensional ℂ V] [Nontrivial V]
    (R : Extension α →* (Module.End ℂ V)ˣ) (hR : IsIrreducibleRepresentation R)
    (hχ : ∀ a : A, LinearMap.trace ℂ V (R (central α a)).val =
      (a.val : ℂ) * LinearMap.trace ℂ V (R 1).val) (a : A) :
    R (central α a) = scalar a := by
  let T : Module.End ℂ V := (R (central α a)).val
  obtain ⟨z, hz⟩ := T.exists_eigenvalue
  have htop : T.eigenspace z = ⊤ := by
    refine (hR (T.eigenspace z) ?_).resolve_left (Module.End.hasEigenvalue_iff.mp hz)
    intro x v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm : T ((R x).val v) = (R x).val (T v) := by
      change (R (central α a) * R x).val v = (R x * R (central α a)).val v
      rw [← map_mul, ← map_mul, central_mul_comm α]
    rw [hcomm, hv, map_smul]
  have hT : T = z • (1 : Module.End ℂ V) := by
    ext v
    exact Module.End.mem_eigenspace_iff.mp (show v ∈ T.eigenspace z by simp [htop])
  have htrace : LinearMap.trace ℂ V T = (a.val : ℂ) * (Module.finrank ℂ V : ℂ) := by
    simpa [T] using hχ a
  rw [hT, map_smul, LinearMap.trace_one, smul_eq_mul] at htrace
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  apply Units.ext
  change T = (scalar a).val
  rw [hT, scalar_val, mul_right_cancel₀ hdim htrace]

private def liftProjective (ρ : G → (Module.End ℂ V)ˣ)
    (hρ : ∀ g h, ρ g * ρ h = scalar (α g h) * ρ (g * h)) :
    Extension α →* (Module.End ℂ V)ˣ where
  toFun x := scalar x.coefficient * ρ x.base
  map_one' := by
    have h : ρ 1 = scalar (α 1 1) :=
      mul_right_cancel (by simpa only [one_mul] using hρ 1 1)
    change scalar (α 1 1)⁻¹ * ρ 1 = 1
    rw [h, ← scalar_mul, inv_mul_cancel, scalar_one]
  map_mul' x y := by
    change scalar (x.coefficient * y.coefficient * α x.base y.base) * ρ (x.base * y.base) =
      (scalar x.coefficient * ρ x.base) * (scalar y.coefficient * ρ y.base)
    calc
      _ = (scalar x.coefficient * scalar y.coefficient) * (ρ x.base * ρ y.base) := by
        rw [hρ, scalar_mul, scalar_mul, mul_assoc]
      _ = _ := by
        rw [mul_assoc, ← mul_assoc (scalar y.coefficient), scalar_mul_comm y.coefficient (ρ x.base)]
        simp only [mul_assoc]

private theorem lift_central (ρ : G → (Module.End ℂ V)ˣ)
    (hρ : ∀ g h, ρ g * ρ h = scalar (α g h) * ρ (g * h)) (a : A) :
    liftProjective α ρ hρ (central α a) = scalar a := by
  have h : ρ 1 = scalar (α 1 1) :=
    mul_right_cancel (by simpa only [one_mul] using hρ 1 1)
  change scalar (a * (α 1 1)⁻¹) * ρ 1 = scalar a
  rw [h, ← scalar_mul, mul_assoc, inv_mul_cancel, mul_one]

private theorem lift_section (ρ : G → (Module.End ℂ V)ˣ)
    (hρ : ∀ g h, ρ g * ρ h = scalar (α g h) * ρ (g * h)) (g : G) :
    liftProjective α ρ hρ (representative α g) = ρ g := by
  change scalar (1 : A) * ρ g = ρ g
  rw [scalar_one, one_mul]

theorem extract [FiniteDimensional ℂ V] [Nontrivial V] (χ : G → ℂ) :
    (∃ ρ : G → (Module.End ℂ V)ˣ,
      (∀ g h, ρ g * ρ h = scalar (α g h) * ρ (g * h)) ∧
      IsIrreducibleRepresentation ρ ∧
      ∀ g, LinearMap.trace ℂ V (ρ g).val = χ g) ↔
    (∃ R : Extension α →* (Module.End ℂ V)ˣ,
      IsIrreducibleRepresentation R ∧
      (∀ a : A, LinearMap.trace ℂ V (R (central α a)).val =
        (a.val : ℂ) * LinearMap.trace ℂ V (R 1).val) ∧
      ∀ g, LinearMap.trace ℂ V (R (representative α g)).val = χ g) := by
  constructor
  · rintro ⟨ρ, hρ, hirr, hχ⟩
    let R := liftProjective α ρ hρ
    have hcentral := lift_central α ρ hρ
    have hrestrict := lift_section α ρ hρ
    refine ⟨R, (irreducible_iff_restrict α R hcentral).mp ?_, ?_, ?_⟩
    · simpa only [R, hrestrict] using hirr
    · intro a
      rw [hcentral a, map_one, scalar_val, map_smul, smul_eq_mul]
      rfl
    · intro g
      rw [hrestrict g]
      exact hχ g
  · rintro ⟨R, hR, hcentral, hχ⟩
    have hscalar := scalar_of_character α R hR hcentral
    refine ⟨fun g => R (representative α g), ?_, (irreducible_iff_restrict α R hscalar).mpr hR, hχ⟩
    intro g h
    rw [← map_mul, section_mul α, map_mul, hscalar]

end Characters

end OMA.P_mo_238715

theorem OMA.solution : type_of% @OMA.S_mo_238715.main := by
  intro G _ _ A _ _ α hα V _ _ _ _ χ
  letI : Fact (OMA.S_mo_238715.IsCocycle α) := ⟨hα⟩
  exact OMA.P_mo_238715.extract α χ
