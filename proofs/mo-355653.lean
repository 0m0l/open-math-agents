import OMAStatements.S_mo_355653

open OMA.S_mo_355653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355653.main) := by
  intro h
  let H := Multiplicative ℤ
  letI : Group H := inferInstanceAs (Group (Multiplicative ℤ))
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := ⟨rfl⟩
  letI : TopologicalSpace (Option H) := ⊥
  letI : DiscreteTopology (Option H) := ⟨rfl⟩
  letI : TopologicalSpace Unit := ⊥
  letI : DiscreteTopology Unit := ⟨rfl⟩
  let p : H → Unit := fun _ => ()
  let r : Option H → H := fun x => x.getD 1
  have hp : Principal (G := H) p := by
    refine ⟨continuous_of_discreteTopology, ?_, ?_, ?_, ?_⟩
    · exact ⟨continuous_of_discreteTopology⟩
    · intro g e
      rfl
    · intro b
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 1,
        continuous_const, fun x => Subsingleton.elim _ _⟩
    · refine ⟨fun z => z.val.1 * z.val.2⁻¹, continuous_of_discreteTopology, ?_⟩
      intro z g
      change g * z.val.2 = z.val.1 ↔ z.val.1 * z.val.2⁻¹ = g
      exact eq_mul_inv_iff_mul_eq.symm.trans eq_comm
  have hr : NormalCover r := by
    refine ⟨IsCoveringMap.of_discreteTopology r, fun g => ⟨some g, rfl⟩, ?_⟩
    intro x y hxy
    letI : DecidableEq (Option H) := Classical.decEq _
    refine ⟨(Equiv.swap x y).toHomeomorphOfDiscrete, ?_, ?_⟩
    · intro z
      change r (Equiv.swap x y z) = r z
      rw [Equiv.swap_apply_def]
      split_ifs with hx hy
      · simpa [hx] using hxy.symm
      · simpa [hy] using hxy
      · rfl
    · exact Equiv.swap_apply_left x y
  obtain ⟨G', B', gG, tG, tgG, tB, act, p', qG, qB,
    hp', hqG, hqB, hb, ha⟩ := h H H Unit (Option H) p r hp hr
  letI : Group G' := gG
  letI : MulAction G' (Option H) := act
  let k : H := Multiplicative.ofAdd (1 : ℤ)
  have hk : k ≠ 1 := by decide
  obtain ⟨g, hg⟩ := hqG.2.1 k
  have unique : ∀ x : Option H, r x = k → x = some k := by
    intro x hx
    cases x with
    | none => exact (hk hx.symm).elim
    | some a =>
      change a = k at hx
      rw [hx]
  have h₀ : r (g • (none : Option H)) = k := by
    rw [ha, hg]
    change k * 1 = k
    exact mul_one _
  have h₁ : r (g • (some (1 : H))) = k := by
    rw [ha, hg]
    change k * 1 = k
    exact mul_one _
  have he : (none : Option H) = some 1 :=
    smul_left_cancel g ((unique _ h₀).trans (unique _ h₁).symm)
  cases he
