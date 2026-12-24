import OMAStatements.S_mo_199049
import Mathlib.Analysis.Calculus.FDeriv.Const

open OMA.S_mo_199049 Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro h
  let a : HolomorphicGermAtZero :=
    ⟨(id : ℂ → ℂ), id, differentiable_id, rfl⟩
  let b : HolomorphicGermAtZero :=
    ⟨(fun _ : ℂ => (0 : ℂ)), fun _ => 0, differentiable_const 0, rfl⟩
  have hab : a = b := h.1 (show evalAtZero a = evalAtZero b from rfl)
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), z = 0 :=
    Germ.coe_eq.mp (show ((id : ℂ → ℂ) : Germ (𝓝 (0 : ℂ)) ℂ) =
      ((fun _ : ℂ => (0 : ℂ)) : Germ (𝓝 (0 : ℂ)) ℂ) from congrArg Subtype.val hab)
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨z, hz, hne⟩ := ((he.filter_mono nhdsWithin_le_nhds).and hn).exists
  exact hne hz
