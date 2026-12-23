import OMAStatements.S_mo_207603

open OMA.S_mo_207603

private lemma diagRel_equiv {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y] :
    Equivalence (DiagRel G (Y := Y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, y⟩
    exact ⟨1, by simp⟩
  · rintro ⟨a, y⟩ ⟨b, z⟩ ⟨g, hg⟩
    have h1 : g.1 * a = b := congrArg Prod.fst hg
    have h2 : g • y = z := congrArg Prod.snd hg
    refine ⟨g⁻¹, ?_⟩
    apply Prod.ext
    · dsimp only
      rw [← h1, Subgroup.coe_inv, ← mul_assoc, inv_mul_cancel, one_mul]
    · dsimp only
      rw [← h2, inv_smul_smul]
  · rintro ⟨a, y⟩ ⟨b, z⟩ ⟨c, w⟩ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    have h1a : g₁.1 * a = b := congrArg Prod.fst hg₁
    have h1b : g₁ • y = z := congrArg Prod.snd hg₁
    have h2a : g₂.1 * b = c := congrArg Prod.fst hg₂
    have h2b : g₂ • z = w := congrArg Prod.snd hg₂
    refine ⟨g₂ * g₁, ?_⟩
    apply Prod.ext
    · dsimp only
      rw [Subgroup.coe_mul, mul_assoc, h1a, h2a]
    · dsimp only
      rw [mul_smul, h1b, h2b]

private lemma quot_mk_eq_iff {A Y : Type*} [CommGroup A] (G : Subgroup A) [MulAction G Y]
    {p q : A × Y} :
    Quot.mk (DiagRel G (Y := Y)) p = Quot.mk (DiagRel G (Y := Y)) q ↔ DiagRel G p q := by
  constructor
  · intro h
    let P : Quot (DiagRel G (Y := Y)) → Prop :=
      Quot.lift (fun x => DiagRel G p x) fun x y hxy =>
        propext ⟨fun hpx => (diagRel_equiv G).trans hpx hxy,
                 fun hpy => (diagRel_equiv G).trans hpy ((diagRel_equiv G).symm hxy)⟩
    have hp : P (Quot.mk (DiagRel G (Y := Y)) p) := (diagRel_equiv G).refl p
    rw [h] at hp
    exact hp
  · exact Quot.sound

theorem OMA.solution : type_of% @OMA.S_mo_207603.main := by
  intro A Y _ G _ hfree
  refine ⟨fun g ⟨a, y⟩ hp => hfree g y (congrArg Prod.snd hp), ?_⟩
  let act : A → Quot (DiagRel G (Y := Y)) → Quot (DiagRel G (Y := Y)) := fun a =>
    Quot.lift (fun p => Quot.mk (DiagRel G (Y := Y)) (a * p.1, p.2)) (by
      rintro ⟨b, y⟩ ⟨c, z⟩ ⟨g, hg⟩
      have h1 : g.1 * b = c := congrArg Prod.fst hg
      have h2 : g • y = z := congrArg Prod.snd hg
      apply Quot.sound
      refine ⟨g, ?_⟩
      apply Prod.ext
      · dsimp only
        rw [← h1, mul_left_comm]
      · exact h2)
  refine ⟨act, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a x hx
    refine Quot.inductionOn x (fun ⟨b, y⟩ => ?_) hx
    intro h
    obtain ⟨g, hg⟩ := (quot_mk_eq_iff G).mp h
    have h1 : g.1 * (a * b) = b := congrArg Prod.fst hg
    have h2 : g • y = y := congrArg Prod.snd hg
    have hg1 : g = 1 := hfree g y h2
    rw [hg1, OneMemClass.coe_one, one_mul] at h1
    exact mul_right_cancel (h1.trans (one_mul b).symm)
  · rintro ⟨g, hgne⟩ ⟨y₀⟩ φ hφ ⟨c, hc⟩
    have hrel : Quot.mk (DiagRel G (Y := Y)) (1, y₀) =
        Quot.mk (DiagRel G (Y := Y)) (g.1, g • y₀) := by
      apply Quot.sound
      exact ⟨g, by simp⟩
    have h1 : φ (Quot.mk _ (1, y₀)) = c := hc y₀
    have h2 : φ (Quot.mk _ (g.1, g • y₀)) = g.1 * c := by
      have heq : Quot.mk (DiagRel G (Y := Y)) (g.1, g • y₀) =
          act g.1 (Quot.mk _ (1, g • y₀)) := by
        change _ = Quot.mk _ (g.1 * 1, g • y₀)
        rw [mul_one]
      rw [heq, hφ g.1 (Quot.mk _ (1, g • y₀)), hc (g • y₀)]
    rw [hrel, h2] at h1
    have hg1 : g.1 = 1 := mul_right_cancel (h1.trans (one_mul c).symm)
    exact hgne (Subtype.ext hg1)
