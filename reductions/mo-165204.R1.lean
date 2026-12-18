import OMAStatements.S_mo_165204

-- Credit: @bigdegenenergy
namespace OMA.R_mo_165204_R1

open OMA.S_mo_165204 (DoublyTransitive IsNCycle Stab01 Norm01 orbitOf)

/-- In the 3-transitive case the two-point stabilizer has just one orbit
on the remaining points. This does not need a full cycle. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
    (∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f) →
    ∀ x : Fin (m + 3), x ≠ 0 → x ≠ 1 →
      orbitOf (Stab01 G) x = {y | y ≠ 0 ∧ y ≠ 1}

/-- The remaining case: double transitivity and a full cycle, without
3-transitivity. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
    DoublyTransitive G → (∃ g ∈ G, IsNCycle g) →
    ¬ (∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f) →
    ∃ x : Fin (m + 3), 2 ≤ x ∧
      ∀ ν ∈ Norm01 G, ν '' orbitOf (Stab01 G) x = orbitOf (Stab01 G) x

theorem h1_proved : H1 := by
  intro m G h3 x hx0 hx1
  ext y
  change (∃ g ∈ Stab01 G, g x = y) ↔ y ≠ 0 ∧ y ≠ 1
  constructor
  · rintro ⟨g, ⟨_, hg0, hg1⟩, hgy⟩
    exact ⟨fun h => hx0 (g.injective (hgy.trans (h.trans hg0.symm))),
      fun h => hx1 (g.injective (hgy.trans (h.trans hg1.symm)))⟩
  · rintro ⟨hy0, hy1⟩
    have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp
    obtain ⟨g, hg, hg0, hg1, hgy⟩ :=
      h3 0 1 x 0 1 y h01 hx0.symm hx1.symm h01 hy0.symm hy1.symm
    exact ⟨g, ⟨hg, hg0, hg1⟩, hgy⟩

private lemma image_remaining {α : Type*} (ν : Equiv.Perm α) (a b : α)
    (ha : ν a = a) (hb : ν b = b) :
    ν '' {x | x ≠ a ∧ x ≠ b} = {x | x ≠ a ∧ x ≠ b} := by
  ext y
  change (∃ x, (x ≠ a ∧ x ≠ b) ∧ ν x = y) ↔ y ≠ a ∧ y ≠ b
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨fun h => hx₁ (ν.injective (h.trans ha.symm)),
      fun h => hx₂ (ν.injective (h.trans hb.symm))⟩
  · rintro ⟨hy₁, hy₂⟩
    refine ⟨ν.symm y, ⟨?_, ?_⟩, ν.apply_symm_apply y⟩
    · intro h
      exact hy₁ ((ν.apply_symm_apply y).symm.trans ((congrArg ν h).trans ha))
    · intro h
      exact hy₂ ((ν.apply_symm_apply y).symm.trans ((congrArg ν h).trans hb))

theorem main : H1 → H2 → type_of% @OMA.S_mo_165204.main := by
  intro h1 h2 m G hdouble hcycle
  by_cases h3 : ∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f
  · have hx0 : (2 : Fin (m + 3)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change 2 = 0 at hv
      omega
    have hx1 : (2 : Fin (m + 3)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      change 2 = 1 at hv
      omega
    refine ⟨2, le_rfl, ?_⟩
    intro ν hν
    rw [h1 m G h3 2 hx0 hx1]
    exact image_remaining ν 0 1 hν.2.1 hν.2.2
  · exact h2 m G hdouble hcycle h3

end OMA.R_mo_165204_R1
