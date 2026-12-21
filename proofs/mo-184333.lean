import OMAStatements.S_mo_184333

namespace OMA.P_mo_184333
open SchwartzMap MeasureTheory OMA.S_mo_184333
open scoped SchwartzMap InnerProductSpace

theorem L_inj : Function.Injective L := by
  intro f g h
  exact SchwartzMap.injective_toLp (E := Space) (F := Spin) 2 volume h

theorem heis (i j : Fin 3) (g : Pauli) :
    position i (momentum j g) - momentum j (position i g) = if i = j then g else 0 := by
  have hc : ∀ i, (fun x => (coord i) x).HasTemperateGrowth :=
    fun i => (coord i).hasTemperateGrowth
  ext x
  have e1 : ⇑(position i g) = fun y => coord i y • g y := by
    simp only [position, ContinuousLinearMap.coe_coe]
    exact SchwartzMap.smulLeftCLM_apply (hc i) g
  have hd : fderiv ℝ (fun y => coord i y • g y) x =
      coord i x • fderiv ℝ g x + (fderiv ℝ (fun y => coord i y) x).smulRight (g x) :=
    fderiv_smul (coord i).differentiableAt (g.differentiableAt)
  have e2 : momentum j (position i g) x = -(fderiv ℝ (⇑(position i g)) x (Pi.single j 1)) := by
    simp [momentum]
  have e3 : momentum j g x = -(fderiv ℝ (⇑g) x (Pi.single j 1)) := by
    simp [momentum]
  have e4 : ∀ h : Pauli, position i h x = coord i x • h x := by
    intro h
    simp only [position, ContinuousLinearMap.coe_coe]
    exact SchwartzMap.smulLeftCLM_apply_apply (hc i) h x
  rw [SchwartzMap.sub_apply, e2, e1, hd, (coord i).fderiv, e4, e3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_neg, neg_add_rev]
  split_ifs with h
  · subst h
    simp [coord]
  · simp [coord, Ne.symm h]

end OMA.P_mo_184333

open scoped InnerProductSpace
open OMA.S_mo_184333

/-- Creation on Ω embeds the Schwartz space (by the CAR and L² positivity), so each operator
is represented by conjugation, and the commutator reduces to the Leibniz rule. -/
theorem OMA.solution : type_of% @OMA.S_mo_184333.main := by
  intro V _ _ C A Ω hΩ hA hCAR
  have K : ∀ f g : Pauli, A (f, 0) (createPlus C Ω g) = ⟪L f, L g⟫_ℂ • Ω := by
    intro f g
    have := hCAR (f, 0) (g, 0) Ω
    rw [hA, map_zero, add_zero] at this
    simpa [createPlus, pairing] using this
  have U : ∀ h h' : OMA.S_mo_184333.Pauli,
      (∀ f, ⟪OMA.S_mo_184333.L f, OMA.S_mo_184333.L h⟫_ℂ • Ω =
        ⟪OMA.S_mo_184333.L f, OMA.S_mo_184333.L h'⟫_ℂ • Ω) → h = h' := by
    intro h h' H
    have H2 := H (h - h')
    rw [← sub_eq_zero, ← sub_smul, ← inner_sub_right, ← map_sub] at H2
    rcases smul_eq_zero.mp H2 with H3 | H3
    · rw [inner_self_eq_zero] at H3
      have : h - h' = 0 := OMA.P_mo_184333.L_inj (by rw [H3, map_zero])
      exact sub_eq_zero.mp this
    · exact absurd H3 hΩ
  intro T
  have hT : ∀ g, T g = createPlus C Ω g := fun g => rfl
  have hinj : Function.Injective T := by
    intro h h' e
    apply U
    intro f
    rw [← K, ← K, ← hT, ← hT, e]
  have R : ∀ (B : Module.End ℂ OMA.S_mo_184333.Pauli) (D : Module.End ℂ (LinearMap.range T)),
      OMA.S_mo_184333.represents A Ω T B D → ∀ g, (D (T.rangeRestrict g)).val = T (B g) := by
    intro B D hD g
    obtain ⟨h, hh⟩ := (D (T.rangeRestrict g)).prop
    rw [← hh]
    congr 1
    apply U
    intro f
    rw [← K f h, ← hT, hh]
    exact hD f g
  refine ⟨hinj, fun B => ?_, ?_⟩
  · let e := LinearEquiv.ofInjective T hinj
    have he : ∀ g, e g = T.rangeRestrict g := fun g => Subtype.ext rfl
    refine ⟨e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
    · intro f g
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ← he,
        LinearEquiv.symm_apply_apply]
      exact K f (B g)
    · intro D hD
      apply LinearMap.ext
      intro v
      obtain ⟨g, rfl⟩ := T.surjective_rangeRestrict v
      apply Subtype.ext
      rw [R B D hD g]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ← he,
        LinearEquiv.symm_apply_apply]
      rfl
  · intro i j X P hX hP v
    obtain ⟨g, rfl⟩ := T.surjective_rangeRestrict v
    have hPv : P (T.rangeRestrict g) = T.rangeRestrict (OMA.S_mo_184333.momentum j g) :=
      Subtype.ext (R _ _ hP g)
    have hXv : X (T.rangeRestrict g) = T.rangeRestrict (OMA.S_mo_184333.position i g) :=
      Subtype.ext (R _ _ hX g)
    rw [hPv, hXv]
    apply Subtype.ext
    rw [Submodule.coe_sub, R _ _ hX, R _ _ hP, ← map_sub, OMA.P_mo_184333.heis]
    split_ifs <;> simp
