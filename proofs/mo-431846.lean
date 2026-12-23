import OMAStatements.S_mo_431846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431846.main := by
  intro G _ θ _
  set H := OMA.S_mo_431846.fixedSubgroup θ with hH
  have memH : ∀ k, k ∈ H ↔ θ k = k := fun k => Iff.rfl
  let op : G ⧸ H → G ⧸ H → G ⧸ H := Quotient.lift₂ (s₁ := QuotientGroup.leftRel H)
    (s₂ := QuotientGroup.leftRel H) (fun g h => ((g * θ (g⁻¹ * h) : G) : G ⧸ H)) (by
      intro a₁ b₁ a₂ b₂ ha hb
      replace ha : a₁⁻¹ * a₂ ∈ H := QuotientGroup.leftRel_apply.mp ha
      replace hb : b₁⁻¹ * b₂ ∈ H := QuotientGroup.leftRel_apply.mp hb
      rw [QuotientGroup.eq]
      obtain ⟨k, hk, rfl⟩ : ∃ k, k ∈ H ∧ a₂ = a₁ * k := ⟨a₁⁻¹ * a₂, ha, by group⟩
      obtain ⟨k', hk', rfl⟩ : ∃ k', k' ∈ H ∧ b₂ = b₁ * k' := ⟨b₁⁻¹ * b₂, hb, by group⟩
      rw [memH] at hk hk' ⊢
      simp only [mul_inv_rev, map_mul, map_inv, hk, hk']
      group)
  have hop : ∀ g h : G, op (g : G ⧸ H) (h : G ⧸ H) = ((g * θ (g⁻¹ * h) : G) : G ⧸ H) :=
    fun g h => rfl
  refine ⟨op, hop, fun x => ?_, fun x => ⟨fun y z hyz => ?_, fun y => ?_⟩, fun x y z => ?_,
    fun hθ x y => ?_⟩
  · induction x using QuotientGroup.induction_on with
    | H g => rw [hop]; simp
  · induction x using QuotientGroup.induction_on with
    | H g =>
    induction y using QuotientGroup.induction_on with
    | H h₁ =>
    induction z using QuotientGroup.induction_on with
    | H h₂ =>
    rw [hop, hop, QuotientGroup.eq] at hyz
    rw [QuotientGroup.eq, memH]
    rw [memH] at hyz
    have e : (g * θ (g⁻¹ * h₁))⁻¹ * (g * θ (g⁻¹ * h₂)) = θ (h₁⁻¹ * h₂) := by
      simp only [mul_inv_rev, map_mul, map_inv]; group
    rw [e] at hyz
    exact θ.injective hyz
  · induction x using QuotientGroup.induction_on with
    | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
    refine ⟨((g * θ.symm (g⁻¹ * h) : G) : G ⧸ H), ?_⟩
    rw [hop]
    congr 1
    simp
  · induction x using QuotientGroup.induction_on with
    | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
    induction z using QuotientGroup.induction_on with
    | H k =>
    rw [hop, hop, hop, hop, hop]
    congr 1
    simp only [mul_inv_rev, map_mul, map_inv]
    group
  · induction x using QuotientGroup.induction_on with
    | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
    rw [hop, hop]
    congr 1
    simp only [mul_inv_rev, map_mul, map_inv, hθ]
    group
