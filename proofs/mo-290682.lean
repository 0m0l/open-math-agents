import OMAStatements.S_mo_290682
import Mathlib

namespace OMA.S_mo_290682

-- The last two rows of the spanning matrix form the identity throughout.
private noncomputable def u (a b : ℂ) : Vector := ![a, b, 1, 0]
private noncomputable def v : Vector := ![0, 0, 0, 1]

private theorem independent (a b : ℂ) : ∃ j, minors (u a b) v j ≠ 0 := by
  exact ⟨(2, 3), by simp [minors, u, v]⟩

private noncomputable def family (a b : ℂ) : ChowLine :=
  lineOf (u a b) v (independent a b)

-- Polynomial equations holding at every nonzero parameter also hold at zero.
private theorem specializeAtZero {S : Set ChowLine} (hS : ChowClosed S)
    (a b : ℂ → ℂ) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t : ℂ, t ≠ 0 → family (a t) (b t) ∈ S) :
    family (a 0) (b 0) ∈ S := by
  obtain ⟨F, _, hF⟩ := hS
  apply (hF _ _ (independent (a 0) (b 0))).mpr
  intro f hf
  have hu : ∀ i, Continuous (fun t => u (a t) (b t) i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact continuous_const
    · exact continuous_const
  have hm : Continuous (fun t => minors (u (a t) (b t)) v) := by
    apply continuous_pi
    intro j
    exact ((hu j.1).mul continuous_const).sub ((hu j.2).mul continuous_const)
  have hc : IsClosed {t : ℂ | MvPolynomial.eval (minors (u (a t) (b t)) v) f = 0} :=
    isClosed_eq (f.continuous_eval.comp hm) continuous_const
  refine closure_minimal (s := ({0}ᶜ : Set ℂ)) ?_ hc (dense_compl_singleton (0 : ℂ) 0)
  intro t ht
  exact (hF _ _ (independent (a t) (b t))).mp (h t ht) f hf

-- For a point of the chart the first coefficient c must solve ca = 0, cb = 1.
private theorem emptySlice (a b : ℂ) (h : a ≠ 0 ∨ b = 0) :
    family a b ∈ intersectionLocus := by
  change {x : Vector | x ∈ spanPair (u a b) v ∧ x 0 = 0 ∧ x 1 = 1}.Finite
  apply Set.finite_empty.subset
  rintro x ⟨⟨c, d, rfl⟩, h₀, h₁⟩
  simp [u, v] at h₀ h₁
  rcases h with ha | hb
  · simp [h₀.resolve_right ha] at h₁
  · simp [hb] at h₁

-- With a = 0 and b nonzero, the last coordinate ranges over all of ℂ.
private theorem infiniteSlice (b : ℂ) (hb : b ≠ 0) :
    family 0 b ∉ intersectionLocus := by
  let p : ℂ → Vector := fun d j => b⁻¹ * u 0 b j + d * v j
  have hp : Function.Injective p := by
    intro d e he
    simpa [p, u, v] using congrFun he 3
  intro h
  change {x : Vector | x ∈ spanPair (u 0 b) v ∧ x 0 = 0 ∧ x 1 = 1}.Finite at h
  apply Set.infinite_range_of_injective hp
  apply Set.Finite.subset h
  rintro _ ⟨d, rfl⟩
  exact ⟨⟨b⁻¹, d, rfl⟩, by simp [p, u, v], by simp [p, u, v, hb]⟩

end OMA.S_mo_290682

open OMA.S_mo_290682

theorem OMA.solution : type_of% @OMA.S_mo_290682.main := by
  constructor
  · intro h
    exact (specializeAtZero h (fun _ => 0) id continuous_const continuous_id infiniteSlice)
      (emptySlice 0 0 (Or.inr rfl))
  · intro h
    exact infiniteSlice 1 one_ne_zero
      (specializeAtZero h id (fun _ => 1) continuous_id continuous_const
        (fun t ht => emptySlice t 1 (Or.inl ht)))
