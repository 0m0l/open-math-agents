import OMAStatements.S_mo_407382

open OMA.S_mo_407382

theorem OMA.solution : type_of% @OMA.S_mo_407382.main := by
  intro G _ P
  let f : ExtBundle P → (G ⧸ P) × G :=
    Quotient.lift (fun a : G × G => ((a.1 : G ⧸ P), a.1 * a.2)) (by
      rintro a b ⟨p, h₁, h₂⟩
      apply Prod.ext
      · change (a.1 : G ⧸ P) = (b.1 : G ⧸ P)
        apply QuotientGroup.eq.mpr
        rw [h₁]
        simpa using p.property
      · change a.1 * a.2 = b.1 * b.2
        rw [h₁, h₂]
        simp [mul_assoc])
  have hf : Function.Bijective f := by
    constructor
    · intro q r
      refine Quotient.inductionOn₂ q r ?_
      intro a b hab
      have hc : (a.1 : G ⧸ P) = (b.1 : G ⧸ P) := congrArg Prod.fst hab
      have hm : a.1 * a.2 = b.1 * b.2 := congrArg Prod.snd hab
      let p : P := ⟨a.1⁻¹ * b.1, QuotientGroup.eq.mp hc⟩
      apply Quotient.sound
      refine ⟨p, ?_, ?_⟩
      · change b.1 = a.1 * (a.1⁻¹ * b.1)
        simp
      · change b.2 = (a.1⁻¹ * b.1)⁻¹ * a.2
        calc
          b.2 = b.1⁻¹ * (b.1 * b.2) := by simp
          _ = (a.1⁻¹ * b.1)⁻¹ * a.2 := by rw [← hm]; simp [mul_assoc]
    · rintro ⟨c, z⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      refine ⟨mkExt P (g, g⁻¹ * z), ?_⟩
      change ((g : G ⧸ P), g * (g⁻¹ * z)) = ((g : G ⧸ P), z)
      simp
  refine ⟨Equiv.ofBijective f hf, ?_, ?_⟩
  · intros
    rfl
  · intro q k
    refine Quotient.inductionOn q ?_
    intro a
    change ((a.1 : G ⧸ P), a.1 * (a.2 * k)) =
      ((a.1 : G ⧸ P), (a.1 * a.2) * k)
    rw [mul_assoc]
