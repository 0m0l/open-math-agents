import OMAStatements.S_mo_239651
import Mathlib

theorem OMA.W286.key (a : Multiplicative ℤ)
    (ha : a ∈ ({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 3} : Finset (Multiplicative ℤ))) :
    {b : Multiplicative ℤ | b ∈ ({Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} : Finset (Multiplicative ℤ)) ∧ b ≠ a ∧
        (a * b⁻¹ ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 3,
          (Multiplicative.ofAdd (1:ℤ))⁻¹ * Multiplicative.ofAdd 3} : Set (Multiplicative ℤ)) ∨
         b * a⁻¹ ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 3,
          (Multiplicative.ofAdd (1:ℤ))⁻¹ * Multiplicative.ofAdd 3} : Set (Multiplicative ℤ)))}.ncard
      = 3 := by
  classical
  rw [← Finset.coe_filter, Set.ncard_coe_finset]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_239651.main := by
  refine ⟨Multiplicative ℤ, inferInstance, Multiplicative.ofAdd 1, Multiplicative.ofAdd 3,
    ?_, ?_, ⟨{Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
      Multiplicative.ofAdd 3}, ⟨_, Finset.mem_insert_self _ _⟩, OMA.W286.key⟩⟩
  · intro g hg
    rw [orderOf_eq_zero_iff']
    intro n hn h
    apply hg
    have : n • Multiplicative.toAdd g = 0 := by
      rw [← toAdd_pow, h]; rfl
    rcases smul_eq_zero.mp this with h1 | h1
    · omega
    · simpa using congrArg Multiplicative.ofAdd h1
  · rw [eq_top_iff]
    intro g _
    have hx : Multiplicative.ofAdd (1:ℤ) ∈ Subgroup.closure
        ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 3} : Set (Multiplicative ℤ)) :=
      Subgroup.subset_closure (by simp)
    have := Subgroup.zpow_mem _ hx (Multiplicative.toAdd g)
    convert this using 1
    rw [← ofAdd_zsmul]; simp
