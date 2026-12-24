import OMAStatements.S_mo_55176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_55176.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Sum of multiplicities equals g * m
    intro g m r s hrs
    rw [← Finset.sum_add_distrib]
    calc ∑ ν : Fin g, (r ν + s ν) = ∑ _ν : Fin g, m :=
          Finset.sum_congr rfl fun ν _ ↦ hrs ν
      _ = g * m := by simp
  · -- 2. Self-dual CM-type criterion
    intro g m r s hrs
    have hiff : (∀ ν : Fin g, r ν = s ν) ↔ (∀ ν : Fin g, 2 * r ν = m) := by
      constructor <;> intro h ν <;> have := hrs ν <;> have := h ν <;> omega
    refine ⟨hiff, ?_, ?_⟩
    · intro hg hfix
      have h2 := hiff.mp hfix ⟨0, hg⟩
      exact ⟨r ⟨0, hg⟩, by omega⟩
    · intro hg hm hfix
      have h2 := hiff.mp hfix ⟨0, hg⟩
      omega
  · -- 3. Orbit-stabilizer identity for reflex field degree
    intro G T _ _ _ Φ
    classical
    have : Finite (MulAction.orbit G Φ) := Set.finite_range (fun g : G ↦ g • Φ)
    have : Fintype G := Fintype.ofFinite G
    have : Fintype (MulAction.orbit G Φ) := Fintype.ofFinite _
    have : Fintype (MulAction.stabilizer G Φ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G Φ
  · -- 4. Classical CM-type count = 2^g
    intro g
    let e : {p : (Fin g → ℕ) × (Fin g → ℕ) // ∀ ν : Fin g, p.1 ν + p.2 ν = 1} ≃
        (Fin g → Bool) :=
      { toFun := fun p ν ↦ decide (p.1.1 ν = 1)
        invFun := fun b ↦
          ⟨(fun ν ↦ if b ν then 1 else 0, fun ν ↦ if b ν then 0 else 1),
           fun ν ↦ by dsimp only; cases b ν <;> decide⟩
        left_inv := fun ⟨⟨r, s⟩, hrs⟩ ↦ by
          apply Subtype.ext; apply Prod.ext <;> funext ν
          · change (if decide (r ν = 1) = true then 1 else 0) = r ν
            have h := hrs ν; dsimp only at h; by_cases hr : r ν = 1 <;> simp [hr] <;> omega
          · change (if decide (r ν = 1) = true then 0 else 1) = s ν
            have h := hrs ν; dsimp only at h; by_cases hr : r ν = 1 <;> simp [hr] <;> omega
        right_inv := fun b ↦ by
          funext ν; dsimp only; by_cases h : b ν = true <;> simp [h] }
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.card_eq_fintype_card, Fintype.card_fin]
