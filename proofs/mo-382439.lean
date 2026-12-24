import OMAStatements.S_mo_382439
import Mathlib.Tactic.Group

open OMA.S_mo_382439

theorem OMA.solution : type_of% @OMA.S_mo_382439.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H P Q _ _ π actG actH _ unitH assocH
    constructor
    · intro f equiv
      refine ⟨?_, ?_, ?_⟩
      · intro p g h
        simp only [inducedAssocMap, equiv, assocH]
      · intro p h₁ h₂
        exact (assocH (f p) h₁ h₂).symm
      · intro p
        exact unitH (f p)
    · intro γ balanced equiv
      constructor
      · intro p g
        change γ (actG p g) 1 = actH (γ p 1) (π g)
        rw [balanced, mul_one, ← equiv, one_mul]
      · intro p h
        change actH (γ p 1) h = γ p h
        rw [← equiv, one_mul]
  · intro H P₁ P₂ Q _ actH f₁ f₂ φ unitH
    constructor
    · intro base p h
      simp only [inducedAssocMap, base]
    · intro assoc p
      simpa only [inducedAssocMap, unitH] using assoc p 1
  · intro G H P Q _ _ π actG actH f equiv unitG _ transG freeG unitH
      freeH transH ontoπ inhabP
    have ontoF : Function.Surjective f := by
      intro y
      obtain ⟨p⟩ := inhabP
      obtain ⟨h, hh⟩ := transH (f p) y
      obtain ⟨g, hg⟩ := ontoπ h
      exact ⟨actG p g, by rw [equiv, hg, hh]⟩
    have fiber (p₁ p₂ : P) :
        f p₁ = f p₂ ↔ ∃ k : G, π k = 1 ∧ actG p₁ k = p₂ := by
      constructor
      · intro same
        obtain ⟨k, hk⟩ := transG p₁ p₂
        refine ⟨k, freeH (f p₁) (f p₁) (π k) 1 ?_ rfl, hk⟩
        rw [← equiv, hk, unitH, same]
      · rintro ⟨k, hπ, hk⟩
        rw [← hk, equiv, hπ, unitH]
    refine ⟨ontoF, fiber, ?_⟩
    intro ε hε kernel y
    obtain ⟨p₀, hp₀⟩ := ontoF y
    refine ⟨p₀, hp₀, ?_, ?_⟩
    · intro h
      exact hε (freeG p₀ ε 1 (h.trans (unitG p₀).symm))
    · intro p
      constructor
      · intro hp
        obtain ⟨k, hk, hkp⟩ := (fiber p₀ p).mp (hp₀.trans hp.symm)
        rcases (kernel k).mp hk with rfl | rfl
        · exact Or.inl (hkp.symm.trans (unitG p₀))
        · exact Or.inr hkp.symm
      · rintro (rfl | rfl)
        · exact hp₀
        · rw [equiv, (kernel ε).mpr (Or.inr rfl), unitH, hp₀]
  · intro I G H _ _ π g t mulπ invπ cocycle lift
    let c := cechObstruction t
    have inKernel (a b d : I) : π (c a b d) = 1 := by
      change π (t a b * t b d * (t a d)⁻¹) = 1
      rw [mulπ, mulπ, invπ, lift, lift, lift, cocycle, mul_inv_cancel]
    have expand (a b d : I) : c a b d * t a d = t a b * t b d := by
      change t a b * t b d * (t a d)⁻¹ * t a d = t a b * t b d
      group
    refine ⟨inKernel, ?_, ?_, ?_⟩
    · intro central a b d e
      change c b d e * c a b e = c a b d * c a d e
      apply mul_right_cancel (b := t a e)
      calc
        (c b d e * c a b e) * t a e = c b d e * (t a b * t b e) := by
          rw [mul_assoc (c b d e), expand a b e]
        _ = t a b * (t b d * t d e) := by
          rw [← mul_assoc (c b d e), central _ _ (inKernel b d e),
            mul_assoc (t a b), expand b d e]
        _ = (t a b * t b d) * t d e := (mul_assoc _ _ _).symm
        _ = (c a b d * c a d e) * t a e := by
          rw [mul_assoc (c a b d), expand a d e, ← mul_assoc (c a b d), expand a b d]
    · intro central lam hlam a b d
      change (lam a b * t a b) * (lam b d * t b d) * (lam a d * t a d)⁻¹ =
        lam a b * lam b d * (lam a d)⁻¹ * (t a b * t b d * (t a d)⁻¹)
      calc
        _ = lam a b * (t a b * lam b d) * t b d * (t a d)⁻¹ * (lam a d)⁻¹ := by
          rw [mul_inv_rev]
          group
        _ = (lam a b * lam b d) * c a b d * (lam a d)⁻¹ := by
          rw [← central (lam b d) (t a b) (hlam b d)]
          change _ = (lam a b * lam b d) * (t a b * t b d * (t a d)⁻¹) * (lam a d)⁻¹
          group
        _ = lam a b * lam b d * (lam a d)⁻¹ * c a b d := by
          rw [mul_assoc, central _ _ (inKernel a b d), ← mul_assoc]
    · constructor
      · intro vanish a b d
        exact mul_inv_eq_one.mp (vanish a b d)
      · intro lifted a b d
        exact mul_inv_eq_one.mpr (lifted a b d)
