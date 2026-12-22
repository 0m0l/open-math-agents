import OMAReductions.R_mo_501488_R1

-- Reduction mo-501488.R1.H2.R1 of step mo-501488.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_501488_R1_H2_R1

open Cardinal

/-- The coordinate axes in the product of I copies of the real line. -/
theorem axes (I : Type) (hi : ℵ₀ ≤ #I) (hc : #I ≤ 𝔠) :
    ∃ (X : Type) (_ : TopologicalSpace X), #X = 𝔠 ∧ ConnectedSpace X ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = 2 ^ #I := by
  classical
  have : Infinite I := Cardinal.infinite_iff.mpr hi
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  let f : I × ℝ → I → ℝ := fun p j => if j = p.1 then p.2 else 0
  let X : Set (I → ℝ) := Set.range f
  let line (i : I) (t : ℝ) : X := ⟨f (i,t), ⟨(i,t), rfl⟩⟩
  have at_i (i : I) (t : ℝ) : (line i t).val i = t := by simp [line, f]
  have cont (i : I) : Continuous (fun t : ℝ => f (i,t)) := by
    refine continuous_pi fun j => ?_
    by_cases h : j = i
    · simp only [f, if_pos h]
      exact continuous_id'
    · simpa only [f, if_neg h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have cline (i : I) : Continuous (line i) :=
    (cont i).subtype_mk (fun t => (show f (i,t) ∈ X from ⟨(i,t), rfl⟩))
  refine ⟨X, inferInstance, ?_, ?_, inferInstance, ?_⟩
  · apply le_antisymm
    · calc
        #X ≤ #(I × ℝ) := mk_range_le
        _ = #I * 𝔠 := by simp [mk_prod, mk_real]
        _ = 𝔠 := Cardinal.mul_eq_right aleph0_le_continuum hc (mk_ne_zero I)
    · rw [← mk_real]
      apply mk_le_of_injective (f := line i₀)
      intro a b hab
      exact (at_i i₀ a).symm.trans ((congrArg (fun x : X => x.val i₀) hab).trans (at_i i₀ b))
  · apply isConnected_iff_connectedSpace.mp
    refine ⟨⟨f (i₀,0), ⟨(i₀,0), rfl⟩⟩, ?_⟩
    have cover : X = ⋃ i : I, Set.range (fun t : ℝ => f (i,t)) := by
      ext y
      constructor
      · rintro ⟨⟨i,t⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, t, rfl⟩
      · intro h
        obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp h
        exact ⟨(i,t), rfl⟩
    rw [cover]
    apply isPreconnected_iUnion _ (fun i => (isConnected_range (cont i)).isPreconnected)
    refine ⟨0, Set.mem_iInter.mpr fun i => ⟨0, ?_⟩⟩
    funext j
    simp [f]
  · apply le_antisymm
    · -- An open set is determined by its inverse images on all the lines.
      let trace : {s : Set X | IsOpen s} → I → {s : Set ℝ | IsOpen s} :=
        fun U i => ⟨line i ⁻¹' U.val, U.property.preimage (cline i)⟩
      have inj : Function.Injective trace := by
        intro U V h
        apply Subtype.ext
        ext x
        obtain ⟨x, ⟨⟨i,t⟩, rfl⟩⟩ := x
        change t ∈ (trace U i).val ↔ t ∈ (trace V i).val
        rw [h]
      have hr : #{s : Set ℝ | IsOpen s} = 𝔠 :=
        OMA.R_mo_501488_R1.secondCountable_open_cardinality ℝ
      calc
        #{s : Set X | IsOpen s} ≤ #(I → {s : Set ℝ | IsOpen s}) := mk_le_of_injective inj
        _ = 𝔠 ^ #I := by simp [hr]
        _ = 2 ^ #I := by
          rw [← two_power_aleph0, ← Cardinal.power_mul, Cardinal.mul_eq_right hi hi aleph0_ne_zero]
    · -- The selected nonzero coordinates can be recovered at the unit vectors.
      let U (i : I) : Set X := {x | x.val i ≠ 0}
      have ho (i : I) : IsOpen (U i) :=
        isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
      let encode (A : Set I) : {s : Set X | IsOpen s} :=
        ⟨⋃ i ∈ A, U i, isOpen_biUnion fun i _ => ho i⟩
      have test (A : Set I) (i : I) : line i 1 ∈ (encode A).val ↔ i ∈ A := by
        change line i 1 ∈ (⋃ j ∈ A, U j) ↔ i ∈ A
        constructor
        · intro h
          obtain ⟨j, hj, hne⟩ := Set.mem_iUnion₂.mp h
          by_cases he : j = i
          · exact he ▸ hj
          · simp [U, line, f, he] at hne
        · intro h
          exact Set.mem_iUnion₂.mpr ⟨i, h, by simp [U, at_i]⟩
      rw [← mk_set]
      apply mk_le_of_injective (f := encode)
      intro A B h
      ext i
      rw [← test A i, ← test B i, h]

/-- Remaining cardinalities fixed by countable exponentiation. -/
def H1 : Prop :=
  ∀ μ : Cardinal.{0}, 𝔠 < μ → μ ≤ 2 ^ 𝔠 →
    (∀ I : Type, ℵ₀ ≤ #I → #I ≤ 𝔠 → μ ≠ 2 ^ #I) → μ ^ ℵ₀ = μ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X = 𝔠 ∧ ConnectedSpace X ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ

/-- Remaining cardinalities strictly increased by countable exponentiation. -/
def H2 : Prop :=
  ∀ μ : Cardinal.{0}, 𝔠 < μ → μ ≤ 2 ^ 𝔠 →
    (∀ I : Type, ℵ₀ ≤ #I → #I ≤ 𝔠 → μ ≠ 2 ^ #I) → μ ^ ℵ₀ ≠ μ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X = 𝔠 ∧ ConnectedSpace X ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ

theorem main : H1 → H2 → OMA.R_mo_501488_R1.H2 := by
  intro h₁ h₂ μ hl hu
  by_cases h : ∃ I : Type, ℵ₀ ≤ #I ∧ #I ≤ 𝔠 ∧ μ = 2 ^ #I
  · obtain ⟨I, hi, hc, rfl⟩ := h
    exact axes I hi hc
  · have hn : ∀ I : Type, ℵ₀ ≤ #I → #I ≤ 𝔠 → μ ≠ 2 ^ #I :=
      fun I hi hc he => h ⟨I, hi, hc, he⟩
    by_cases he : μ ^ ℵ₀ = μ
    · exact h₁ μ hl hu hn he
    · exact h₂ μ hl hu hn he

end OMA.R_mo_501488_R1_H2_R1
