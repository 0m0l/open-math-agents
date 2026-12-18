import OMAStatements.S_mo_431846
import Mathlib

/-!
Define the operation through chosen representatives and show it does not depend on them
(changing representatives by fixed elements only changes the result by a fixed element).
All quandle axioms then reduce to identities in `G` computed with `map_mul`, `map_inv`, `group`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431846.main := by
  intro G _ θ _
  have key : ∀ g h : G,
      (((g : G ⧸ OMA.S_mo_431846.fixedSubgroup θ).out *
        θ (((g : G ⧸ OMA.S_mo_431846.fixedSubgroup θ).out)⁻¹ *
          ((h : G ⧸ OMA.S_mo_431846.fixedSubgroup θ).out)) : G) :
          G ⧸ OMA.S_mo_431846.fixedSubgroup θ) =
        ((g * θ (g⁻¹ * h) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) := by
    intro g h
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (OMA.S_mo_431846.fixedSubgroup θ) g
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (OMA.S_mo_431846.fixedSubgroup θ) h
    rw [hk, hl, QuotientGroup.eq]
    have hk' : θ (k : G) = k := k.2
    have hl' : θ (l : G) = l := l.2
    have e : (g * k * θ ((g * k)⁻¹ * (h * l)))⁻¹ * (g * θ (g⁻¹ * h)) = (l : G)⁻¹ := by
      simp only [map_mul, map_inv, hk', hl']
      group
    rw [e]
    exact Subgroup.inv_mem _ l.2
  obtain ⟨op, hop⟩ : ∃ op : G ⧸ OMA.S_mo_431846.fixedSubgroup θ →
      G ⧸ OMA.S_mo_431846.fixedSubgroup θ → G ⧸ OMA.S_mo_431846.fixedSubgroup θ,
      ∀ g h : G, op (g : G ⧸ OMA.S_mo_431846.fixedSubgroup θ)
        (h : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) =
        ((g * θ (g⁻¹ * h) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) :=
    ⟨fun x y => ((x.out * θ (x.out⁻¹ * y.out) : G) : G ⧸ _), key⟩
  refine ⟨op, hop, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [hop, inv_mul_cancel, map_one, mul_one]
  · intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      constructor
      · intro y z
        induction y using QuotientGroup.induction_on with
        | H b =>
          induction z using QuotientGroup.induction_on with
          | H c =>
            intro hyz
            rw [hop, hop, QuotientGroup.eq] at hyz
            rw [QuotientGroup.eq]
            have e : (a * θ (a⁻¹ * b))⁻¹ * (a * θ (a⁻¹ * c)) = θ (b⁻¹ * c) := by
              simp only [map_mul, map_inv]
              group
            rw [e] at hyz
            exact θ.injective hyz
      · intro y
        induction y using QuotientGroup.induction_on with
        | H c =>
          refine ⟨((a * θ.symm (a⁻¹ * c) : G) : G ⧸ _), ?_⟩
          rw [hop, inv_mul_cancel_left, MulEquiv.apply_symm_apply, mul_inv_cancel_left]
  · intro x y z
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        induction z using QuotientGroup.induction_on with
        | H c =>
          rw [hop b c, hop a b, hop a c, hop, hop]
          congr 1
          simp only [map_mul, map_inv]
          group
  · intro hinv x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H c =>
        rw [hop, hop]
        congr 1
        simp only [map_mul, map_inv, hinv]
        group
