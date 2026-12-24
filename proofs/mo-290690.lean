import OMAStatements.S_mo_290690
import Mathlib

open OMA.S_mo_290690

private noncomputable def family (t : ℂ) : Coordinates := ![t, 0, 1]

-- The special plane is disjoint from the divisor.
private theorem special : family 0 ∈ goodCycles := by
  rintro ⟨p, -, hp⟩
  obtain ⟨he, hz⟩ := hp (show p 0 ∈ Set.range p from ⟨0, rfl⟩)
  change p 0 0 = 0 at hz
  change p 0 0 + 0 * p 0 1 + 0 * p 0 2 = 1 at he
  simp [hz] at he

-- Each other plane intersects it in a whole line.
private theorem general (t : ℂ) (ht : t ≠ 0) : family t ∈ goodCyclesᶜ := by
  intro h
  let x : Coordinates := ![0, t⁻¹, 0]
  let y : Coordinates := ![0, t⁻¹, 1]
  have hxy : x ≠ y := fun e => zero_ne_one (α := ℂ) (congrFun e 2)
  apply h
  refine ⟨![x, y], affineIndependent_of_ne ℂ hxy, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [support, divisor, family, x, y, ht]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := by
  rintro ⟨S, hS⟩
  apply (show family 0 ∉ goodCyclesᶜ from fun h => h special)
  rw [hS]
  intro f hf
  have hc : Continuous family := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [family] <;> fun_prop
  have hclosed : IsClosed {t | MvPolynomial.eval (family t) f = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval f).comp hc) continuous_const
  apply closure_minimal _ hclosed ((dense_compl_singleton (0 : ℂ)) 0)
  intro t ht
  have h := general t ht
  rw [hS] at h
  exact h f hf
